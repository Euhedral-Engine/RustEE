// verus: proven
use super::chunk::Chunk;
use super::chunk::raw_owner::{DetachedChunk, recover_raw};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(result => ensures result.slot_values().len() == len)]
fn the_matching_allocation_returns_to_the_box(len: usize) -> Box<Chunk<u64>> {
    proof_decl! {
        let tracked _entry;
        let tracked _seen;
        let tracked _slots;
        let tracked _next;
        let tracked _next_view;
        let ghost _next_stamp;
        let tracked view;
        let tracked custody;
    }
    let boxed = {
        proof_with! { => (Tracked(_entry), Tracked(_seen), Tracked(_slots), Tracked(_next), Tracked(_next_view), Ghost(_next_stamp)) }
        Chunk::<u64>::new(len)
    };
    let owner = {
        proof_with! { => Tracked(view) }
        DetachedChunk::from_box(boxed)
    };
    let pointer = {
        proof_with! { => Tracked(custody) }
        owner.into_raw_parts()
    };
    proof! { ThreadView::contains_refl(view@); }
    verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(custody), Tracked(view)) } }
}
