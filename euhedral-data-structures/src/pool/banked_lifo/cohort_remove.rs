// verus: proven
//! Reading a cohort successor for a conditional removal.

use super::BankedLifo;
#[cfg(verus_keep_ghost)]
use super::LifoHead;
#[cfg(verus_keep_ghost)]
use super::trusted::LinkPublication;
#[cfg(verus_keep_ghost)]
use super::trusted::chain::{ChainEdit, publication_in};
#[cfg(verus_keep_ghost)]
use super::trusted::link_model::SeenLink;
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering::Relaxed;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{group_view_history, load_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl BankedLifo {
    #[inline]
    #[verus_spec(next =>
        with Tracked(view): Tracked<&mut ViewSeen>, Ghost(head): Ghost<&LifoHead>,
            Ghost(link_ns): Ghost<int>, Ghost(publication): Ghost<LinkPublication>
            -> seen: Tracked<SeenLink>
        requires
            head.uses(self, link_ns), slot < self.capacity(),
            publication_in(self.link_directory(), slot, Some(publication)),
            publication.seen(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            slot < self.links@.len(),
            seen@.load.order == Relaxed,
            seen@.point.loc() == publication.point.loc(),
            seen@.receipt.instance_id() == publication.id,
            publication.write.at <= seen@.load.timestamp,
            load_relaxed(seen@.point, old(view)@, final(view)@, next, seen@.load.timestamp, seen@.load.message_view),
            ChainEdit::Pop(seen@, old(view)@).valid(self.link_directory(), final(view)@, slot, next, Some(publication)),
        no_unwind
    )]
    pub(super) fn root_successor(&self, slot: u32) -> u32 {
        proof_decl! {
            head.project_link(self, slot, link_ns);
            let ghost entered = view@;
            let tracked seen;
        }
        let next = {
            proof_with! { Tracked(view) => Tracked(seen) }
            self.links[slot as usize].load()
        };
        proof! { publication.point.get_timestamp_loc(seen.point, entered); }
        proof_with! { |= Tracked(seen) }
        next
    }
}
