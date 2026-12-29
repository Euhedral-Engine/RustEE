// verus: proven
//! Publication and acquisition of the detached cohort suffix.

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::epoch::CursorObservation;
use super::epoch::Epoch;
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{MemberId, MemberKey};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{EpochAccess, SuffixWalk};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::describes_links;
#[cfg(verus_keep_ghost)]
use super::trusted::pending::BackedDrain;
use super::word::{END, INIT};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

mod finish;
mod pop;
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
use proof::SuffixUpdate;
#[cfg(verus_keep_ghost)]
pub(super) use proof::{CursorStep, InstalledSuffix};

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(first =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(observed): Tracked<&CursorObservation>, Tracked(drain): Tracked<Option<BackedDrain>>,
            Ghost(link_ns): Ghost<int> -> installed: Tracked<InstalledSuffix>
        requires
            epoch.wf(), epoch.can_access(*access, old(vs)@), epoch.cursor_published(*access, old(vs)@),
            matches!(*access, EpochAccess::DrainRecord { .. }) ==>
                drain.is_some() && access.drain_handle() == Some(drain.unwrap().1),
            epoch.ref_count().owns_backing(self.backing@), self.backing_namespace() != epoch.namespace(),
            observed.ready(epoch, *access, old(vs)@), observed.word == sealed, (sealed >> 32) as u32 > 0,
            observed.binding.value().directory == self.link_directory(),
            self.links@.len() == observed.binding.value().limit < END,
            describes_links(self.link_directory(), self.links@),
            forall|index: int| 0 <= index < self.links@.len() ==> {
                let link = #[trigger] self.links@[index];
                link.wf() && link.namespace() == link_ns
            },
            drain.is_some() ==> {
                let (ticket, handle) = drain.unwrap();
                &&& ticket.epoch() == epoch.access_identity(*access)
                &&& ticket.instance() == observed.binding.instance_id()
                &&& handle.instance_id() == self.backing_id()
                &&& handle.key() == (MemberKey { epoch: ticket.epoch(), pending: ticket.instance(), member: MemberId::Drain })
                &&& Some(ticket.domain()) == epoch.access_domain(*access)
            },
        ensures
            final(vs)@.contains(old(vs)@),
            epoch.can_access(*access, final(vs)@), epoch.cursor_published(*access, final(vs)@),
            observed.ready(epoch, *access, final(vs)@),
            installed@.witnessed(epoch, *access, *observed, drain, first, old(vs)@, final(vs)@),
    )]
    pub(super) fn install_suffix(&self, epoch: &Epoch, sealed: u64) -> u32 {
        proof_decl! {
            let ghost invoked = vs@;
            let tracked backing = self.allocator_backing();
            let tracked sampled;
        }
        let known = {
            proof_with! {
                Tracked(&mut *vs), Tracked(access), Tracked(observed), Tracked(drain), Tracked(None),
                    Ghost(self.links@), Ghost(invoked), Tracked(backing) => Tracked(sampled)
            }
            epoch.sample_suffix(Acquire)
        };
        if known != INIT {
            proof_decl! {
                epoch.forward_access(*access, invoked, vs@);
                epoch.keep_cursor_publication(*access, invoked, vs@);
                let ghost (before, after, event) = sampled.3@;
                let tracked installed = InstalledSuffix {
                    notice: sampled.0.tracked_unwrap(), chain: sampled.1, released: sampled.4,
                    update: SuffixUpdate { before, after, event, entered: invoked, exchanged: None },
                };
            }
            return {
                proof_with! { |= Tracked(installed) }
                known
            };
        }

        let cut = (sealed >> 32) as u32;
        let mut slot = sealed as u32;
        // Until a helper publishes the suffix, valid split traversals see the same chain.
        proof_decl! {
            let ghost walk_view = vs@;
            let tracked length_walk;
            let tracked prefix;
            let tracked drain = sampled.2;
        }
        let (count, terminal) = {
            proof_with! { Tracked(&mut *vs), Ghost(link_ns), Ghost(walk_view) => Tracked(length_walk) }
            NextLink::chain_length(&self.links, slot, self.links.len())
        };
        let length = if terminal == END { Some(count) } else { None };
        if let Some(length) = length {
            if let Some(steps) = length.checked_sub(cut) {
                proof_decl! { let tracked trace; }
                let (_, last) = {
                    proof_with! { Tracked(&mut *vs), Ghost(link_ns), Ghost(walk_view) => Tracked(trace) }
                    NextLink::chain_length(&self.links, slot, steps as usize)
                };
                slot = last;
                proof! { prefix = Some(trace); }
            } else {
                slot = END;
                proof! { prefix = None; }
            }
        } else {
            slot = END;
            proof! { prefix = None; }
        }
        proof_decl! {
            let tracked walk = SuffixWalk { length: length_walk, prefix, count: length };
            assert(walk.valid(self.links@, sealed as u32, cut, walk_view));
            assert(walk.slot() == slot);
            epoch.forward_access(*access, invoked, vs@);
            let ghost entered = vs@;
        }
        if slot as usize >= self.links.len() {
            proof_decl! { let tracked sampled; }
            let first = {
                proof_with! {
                    Tracked(&mut *vs), Tracked(access), Tracked(observed), Tracked(drain), Tracked(Some(walk)),
                        Ghost(self.links@), Ghost(walk_view), Tracked(backing) => Tracked(sampled)
                }
                epoch.sample_suffix(AcqRel)
            };
            assert_ne!(first, INIT);
            proof_decl! {
                epoch.forward_access(*access, invoked, vs@);
                epoch.keep_cursor_publication(*access, invoked, vs@);
                let ghost (before, after, event) = sampled.3@;
                let tracked installed = InstalledSuffix {
                    notice: sampled.0.tracked_unwrap(), chain: sampled.1, released: sampled.4,
                    update: SuffixUpdate { before, after, event, entered, exchanged: None },
                };
            }
            return {
                proof_with! { |= Tracked(installed) }
                first
            };
        }

        proof_decl! { let tracked compared; }
        let result = {
            proof_with! {
                Tracked(&mut *vs), Tracked(access), Tracked(observed), Tracked(drain), Tracked(walk),
                    Ghost(self.links@), Ghost(walk_view), Tracked(backing) => Tracked(compared)
            }
            epoch.compare_suffix(INIT, slot)
        };
        proof_decl! {
            epoch.forward_access(*access, invoked, vs@);
            epoch.keep_cursor_publication(*access, invoked, vs@);
            let ghost (before, after, event) = compared.2@;
            let tracked installed = InstalledSuffix {
                notice: compared.0, chain: compared.1, released: compared.3,
                update: SuffixUpdate { before, after, event, entered, exchanged: Some(result.is_ok()) },
            };
        }
        proof_with! { |= Tracked(installed) }
        match result {
            Ok(_) => slot,
            Err(actual) => actual,
        }
    }
}
