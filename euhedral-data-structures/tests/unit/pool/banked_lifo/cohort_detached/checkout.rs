// verus: proven
#![cfg(verus_keep_ghost)]
//! Two actors leave a Drain batch under the same settled membership.

use super::encoding::FIRST_EPOCH;
use super::epoch::{CursorObservation, Epoch};
use super::trusted::backings::{BackingPred, MemberId, MemberKey};
use super::trusted::chain::OwnedChain;
use super::trusted::epoch_word::EpochAccess;
use super::trusted::pending::BackedDrain;
use super::trusted::{ActorPhase, BankedReady, SlotActor, create_open_invariant_credit};
use super::{BankedLifo, LifoHead};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

#[verus_verify]
impl BankedLifo {
    #[verus_spec(first =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&BankedReady>,
            Tracked(access): Tracked<&EpochAccess>, Tracked(observed): Tracked<&CursorObservation>,
            Tracked(drain): Tracked<BackedDrain>, Ghost(link_ns): Ghost<int>,
            Tracked(one): Tracked<SlotActor>, Tracked(two): Tracked<SlotActor>
            -> returned: Tracked<(OwnedChain, SlotActor, SlotActor)>
        requires
            head.uses(self, link_ns), self.slot_actor_capacity() == self.capacity(),
            self.backing_catalog() == self.slot_actor_id(),
            self.epoch_storage_started(*ready), self.free_records.started(ready.record_registration().0),
            epoch.wf(), epoch.can_access(*access, old(vs)@), epoch.cursor_published(*access, old(vs)@),
            epoch.ref_count().owns_backing(self.backing@), self.backing_namespace() != epoch.namespace(),
            observed.ready(epoch, *access, old(vs)@), observed.word == sealed, (sealed >> 32) as u32 > 0,
            observed.binding.value().directory == self.link_directory(),
            observed.binding.value().limit == self.capacity(),
            drain.0.epoch() == epoch.access_identity(*access), drain.0.cut() == 2,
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
            one.instance_id() == self.slot_actor_id(), two.instance_id() == self.slot_actor_id(),
            one.value() == ActorPhase::for_member(drain.1.key()), two.value() == ActorPhase::for_member(drain.1.key()),
            one.key() != two.key(),
        ensures
            returned@.0.order.len() == 2, returned@.0.order[0] == first,
            returned@.1.instance_id() == one.instance_id(), returned@.1.key() == one.key(),
            returned@.2.instance_id() == two.instance_id(), returned@.2.key() == two.key(),
            returned@.1.value() == ActorPhase::Returning(returned@.0.order[0]),
            returned@.2.value() == ActorPhase::Returning(returned@.0.order[1]),
    )]
    pub(in crate::pool::banked_lifo) fn drain_batch_returns(
        &self,
        head: &LifoHead,
        epoch: &Epoch,
        id: usize,
        sealed: u64,
        available: u32,
    ) -> u32 {
        proof_decl! {
            head.project_links(self, link_ns);
            let ghost key = drain.1.key();
            let tracked finished;
        }
        let first = {
            proof_with! {
                Tracked(vs), Tracked(ready), Tracked(access), Tracked(observed), Tracked(drain), Ghost(link_ns)
                    => Tracked(finished)
            }
            self.finish_drain(epoch, id, sealed, available)
        };
        proof_decl! {
            let tracked (chain, settled, _) = finished;
            let ghost slots = chain.order;
            assert(slots.len() == 2);
            assert(self.link_directory().dom().contains(slots[0] as nat));
            assert(self.link_directory().dom().contains(slots[1] as nat));
            let tracked credit = create_open_invariant_credit();
            let tracked backing = self.allocator_backing();
            let tracked catalog = self.slot_actor_catalog();
            let tracked left;
            let tracked right;
        }
        proof! {
            open_atomic_invariant_in_proof!(credit => backing.inner() => registered => {
                BackingPred::opened(backing.constant(), &registered);
                left = BackingPred::checkout_enrolled(&mut registered, catalog, one, &settled, key, slots[0]);
                right = BackingPred::checkout_enrolled(&mut registered, catalog, two, &settled, key, slots[1]);
            });
        }
        proof_with! { |= Tracked((chain, left, right)) }
        first
    }
}
