// verus: proven
//! Publication and acquisition of the detached cohort suffix.

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::epoch::CursorObservation;
use super::epoch::Epoch;
use super::link::NextLink;
#[cfg(verus_keep_ghost)]
use super::trusted::backings::{MemberId, MemberKey, ReleasedBacking, released_for};
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{OwnedChain, top};
#[cfg(verus_keep_ghost)]
use super::trusted::epoch_word::{EpochAccess, SuffixWalk};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::{ChainWalk, describes_links};
#[cfg(verus_keep_ghost)]
use super::trusted::pending::{BackedDrain, PendingSuffix};
use super::word::{END, INIT};
use core::sync::atomic::Ordering::{AcqRel, Acquire};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_fail, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(super) ghost struct SuffixUpdate {
    pub before: AtomicPointsTo<u32>,
    pub after: AtomicPointsTo<u32>,
    pub event: UpdateData,
    pub entered: ThreadView,
    pub exchanged: Option<bool>,
}

pub(super) tracked struct InstalledSuffix {
    pub tracked notice: PendingSuffix,
    pub tracked chain: Option<OwnedChain>,
    pub tracked released: Option<ReleasedBacking>,
    pub ghost update: SuffixUpdate,
}

impl InstalledSuffix {
    pub(super) open spec fn witnessed(
        self, epoch: &Epoch, access: EpochAccess, cursor: CursorObservation, drain: Option<BackedDrain>,
        first: u32, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let update = self.update;
        let event = update.event;
        let (installed_at, slot) = self.notice.value();
        &&& first == slot && first < cursor.binding.value().limit
        &&& self.notice.instance_id() == cursor.binding.instance_id()
        &&& epoch.access_reset(access).suffix.last < installed_at
        &&& update.after.hist().contains_timestamp(installed_at)
        &&& update.after.hist().value(installed_at) == first
        &&& update.entered.contains(invoked) && returned.contains(update.entered)
        &&& update.before.loc() == epoch.suffix_loc() && update.after.loc() == epoch.suffix_loc()
        &&& match update.exchanged {
            Some(true) => {
                &&& event.success_order == AcqRel && event.failure_order == Some(Acquire)
                &&& event.weak == Some(false)
                &&& update.before.hist().is_max_timestamp(event.load_timestamp)
                &&& update.after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& installed_at == event.load_timestamp + 1
                &&& update_success(update.before, update.after, update.entered, returned, INIT, first, AcqRel, event)
            },
            Some(false) => {
                &&& event.success_order == AcqRel && event.failure_order == Some(Acquire)
                &&& event.weak == Some(false)
                &&& update.before == update.after
                &&& installed_at <= event.load_timestamp
                &&& update_fail(update.before, update.after, update.entered, returned, first, Acquire, event)
            },
            None => {
                let order = event.success_order;
                &&& order == Acquire || order == AcqRel
                &&& event.failure_order.is_none() && event.weak.is_none()
                &&& update.before.hist().is_max_timestamp(event.load_timestamp)
                &&& update.after.hist().is_max_timestamp(event.load_timestamp + 1)
                &&& installed_at <= event.load_timestamp
                &&& update_success(update.before, update.after, update.entered, returned, first, first | 0, order, event)
            },
        }
        &&& self.chain.is_some() == drain.is_some()
        &&& self.released.is_some() == drain.is_some()
        &&& drain.is_some() ==> {
            let chain = self.chain.unwrap();
            &&& top(chain.order) == first
            &&& chain.order.len() == drain.unwrap().0.cut()
            &&& chain.order.len() == cursor.binding.value().cut
            &&& chain.valid(cursor.binding.value().directory, returned)
            &&& released_for(self.released.unwrap(), drain.unwrap().1)
        }
    }
}

} // verus!

#[verus_verify]
impl BankedLifo {
    #[verus_spec(first =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(access): Tracked<&EpochAccess>,
            Tracked(observed): Tracked<&CursorObservation>, Tracked(drain): Tracked<Option<BackedDrain>>,
            Ghost(link_ns): Ghost<int> -> installed: Tracked<InstalledSuffix>
        requires
            epoch.wf(), epoch.can_access(*access, old(vs)@), epoch.cursor_published(*access, old(vs)@),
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
        let length = {
            proof_with! { Tracked(&mut *vs), Ghost(link_ns) => Tracked(length_walk) }
            NextLink::chain_length(&self.links, slot)
        };
        if let Some(length) = length {
            if let Some(steps) = length.checked_sub(cut) {
                let mut walked = 0u32;
                proof_decl! { let tracked mut trace = ChainWalk::start(slot, self.links@, walk_view); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.links@.len() < END,
                        walked <= steps, trace.slots.len() == walked + 1, trace.slots.last() == slot,
                        trace.from_links(self.links@, sealed as u32, walk_view), vs@.contains(walk_view),
                        forall|index: int| 0 <= index < self.links@.len() ==> {
                            let link = #[trigger] self.links@[index];
                            link.wf() && link.namespace() == link_ns
                        },
                    ensures
                        trace.from_links(self.links@, sealed as u32, walk_view), vs@.contains(walk_view),
                        trace.slots.last() == slot, trace.slots.len() <= steps + 1,
                        trace.slots.len() < steps + 1 ==> slot >= self.links@.len(),
                    decreases steps - walked,
                ))]
                while walked < steps {
                    let Some(node) = self.links.get(slot as usize) else {
                        break;
                    };
                    proof_decl! { let tracked seen; let ghost before = vs@; }
                    let next = {
                        proof_with! { Tracked(&mut *vs) => Tracked(seen) }
                        node.load()
                    };
                    proof! { trace.extend(seen, self.links@, sealed as u32, walk_view, before); }
                    slot = next;
                    walked += 1;
                }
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
