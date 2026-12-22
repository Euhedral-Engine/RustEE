// verus: proven
//! Removal from the pending prefix of a detached epoch.

#[cfg(verus_keep_ghost)]
use super::super::encoding::FIRST_EPOCH;
#[cfg(verus_keep_ghost)]
use super::super::trusted::backings::{MemberId, MemberKey};
#[cfg(verus_keep_ghost)]
use super::super::trusted::epoch_word::{CursorUser, EpochAccess};
#[cfg(verus_keep_ghost)]
use super::super::trusted::pending::BackedPop;
use super::super::word::cursor;
use super::super::{BankedLifo, LifoHead};
#[cfg(verus_keep_ghost)]
use super::proof::{CursorStep, DetachedPop};
use core::sync::atomic::Ordering::Acquire;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(slot =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(pop): Tracked<BackedPop>, Ghost(link_ns): Ghost<int> -> removed: Tracked<DetachedPop>
        requires
            head.uses(self, link_ns), self.epoch_at(id, pop.0.epoch()),
            {
                let epoch = self.detached_epoch(head, id);
                &&& epoch.can_access(*access, old(vs)@) && epoch.cursor_published(*access, old(vs)@)
                &&& pop.0.epoch() == epoch.access_identity(*access)
                &&& Some(pop.0.instance()) == epoch.access_pending_id(*access)
                &&& Some(pop.0.domain()) == epoch.access_domain(*access)
            },
            pop.0.domain() == (self.link_directory(), self.capacity()),
            pop.1.instance_id() == self.backing_id(),
            pop.1.key() == (MemberKey { epoch: pop.0.epoch(), pending: pop.0.instance(), member: MemberId::Pop(pop.0.id()) }),
            DetachedPop::direct(*access, pop, id == FIRST_EPOCH),
        ensures
            final(vs)@.contains(old(vs)@),
            self.detached_epoch(head, id).can_access(*access, final(vs)@),
            self.detached_epoch(head, id).cursor_published(*access, final(vs)@),
            removed@.witnessed(self.detached_epoch(head, id), *access, pop, slot, old(vs)@, final(vs)@),
    )]
    pub(in crate::pool::banked_lifo) fn pop_detached(&self, head: &LifoHead, id: usize) -> u32 {
        proof_decl! {
            let ghost invoked = vs@;
            let ghost original = pop;
            head.project_links(self, link_ns);
            self.project_epoch_identity(id, pop.0.epoch());
            if id == FIRST_EPOCH {
                head.project_inline_backing(self, link_ns);
            } else {
                self.project_counted_epoch(id, pop.0.epoch());
            }
            let tracked backing = self.allocator_backing();
            let tracked user = CursorUser::Pop(&pop.0);
            let tracked sampled;
        }
        let epoch = self.epoch(head, id);
        let mut current = {
            proof_with! { Tracked(&mut *vs), Tracked(access), Tracked(&user) => Tracked(sampled) }
            epoch.fetch_or_cursor(0, Acquire)
        };
        proof_decl! {
            epoch.forward_access(*access, invoked, vs@);
            assert(current | 0u64 == current) by (bit_vector);
            let ghost (before, after, event) = sampled.0@;
            let ghost initial = CursorStep { before, after, event, entered: invoked, returned: vs@ };
            let ghost sample = sampled.1;
            let tracked mut observed = sampled.1;
            let tracked mut right = pop;
            let ghost mut retries = 0nat;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                epoch == self.detached_epoch(head, id), epoch.wf(),
                epoch.ref_count().owns_backing(*backing), backing.namespace() != epoch.namespace(),
                *backing == self.backing@, backing.constant().1 == self.backing_id(),
                backing.namespace() == self.backing_namespace(),
                right == original, original == pop, DetachedPop::direct(*access, original, id == FIRST_EPOCH),
                right.0.epoch() == epoch.access_identity(*access), Some(right.0.instance()) == epoch.access_pending_id(*access),
                Some(right.0.domain()) == epoch.access_domain(*access),
                right.1.instance_id() == self.backing_id(),
                right.1.key() == (MemberKey { epoch: right.0.epoch(), pending: right.0.instance(), member: MemberId::Pop(right.0.id()) }),
                right.0.domain() == (self.link_directory(), self.capacity()),
                self.links@.len() == self.capacity() < super::super::word::END,
                super::super::trusted::link_model::describes_links(self.link_directory(), self.links@),
                forall|index: int| 0 <= index < self.links@.len() ==> {
                    let link = #[trigger] self.links@[index];
                    link.wf() && link.namespace() == link_ns
                },
                epoch.can_access(*access, vs@), epoch.cursor_published(*access, vs@),
                invoked == old(vs)@, initial.entered == invoked, vs@.contains(invoked), vs@.contains(initial.returned),
                DetachedPop::sampled(initial, sample, epoch, *access),
                observed.ready(epoch, *access, vs@), observed.word == current,
                observed.at() >= sample.at(), retries + observed.rank() <= sample.rank(),
            decreases observed.rank(),
        ))]
        loop {
            let slot = current as u32;
            let cut = (current >> 32) as u32;
            proof_decl! { let tracked mut installed = None; }
            if cut != 0 {
                proof_decl! { let tracked effect; }
                proof_with! {
                    Tracked(&mut *vs), Tracked(access), Tracked(&observed), Tracked(None), Ghost(link_ns) => Tracked(effect)
                }
                self.install_suffix(epoch, current);
                proof! { installed = Some(effect.notice); }
            }
            proof_decl! { let ghost read_view = vs@; let tracked seen; }
            let next = {
                proof_with! { Tracked(&mut *vs) => Tracked(seen) }
                self.links[slot as usize].load()
            };
            proof_decl! {
                let ghost entered = vs@;
                epoch.forward_access(*access, read_view, entered);
                epoch.keep_cursor_publication(*access, read_view, entered);
                let ghost successor = seen;
                let tracked compared;
                let tracked notice = match &installed {
                    Some(token) => Some(token),
                    None => None,
                };
            }
            let next_word = cursor(next, cut);
            let result = {
                proof_with! {
                    Tracked(&mut *vs), Tracked(access), Tracked(right), Tracked(&observed), Tracked(seen),
                    Ghost(read_view), Tracked(notice), Tracked(backing) => Tracked(compared)
                }
                epoch.compare_cursor(current, next_word)
            };
            proof! { epoch.forward_access(*access, entered, vs@); }
            match result {
                Ok(_) => {
                    return {
                        proof_decl! {
                            let ghost (c_before, c_after, c_event) = compared.3@;
                            let tracked removed = DetachedPop {
                                owner: compared.1.tracked_unwrap(), backing: compared.4.tracked_unwrap(), suffix: installed,
                                initial, sample, observed, successor, read_view,
                                compare: CursorStep { before: c_before, after: c_after, event: c_event, entered, returned: vs@ },
                                next: next_word, retries,
                            };
                        }
                        proof_with! { |= Tracked(removed) }
                        slot
                    };
                }
                Err(actual) => {
                    current = actual;
                    proof! {
                        right = compared.0.tracked_unwrap();
                        observed = compared.2.tracked_unwrap();
                        retries = retries + 1;
                    }
                }
            }
        }
    }
}
