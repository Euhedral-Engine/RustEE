// verus: proven
//! Allocation and exact initial permissions for native tagged slots.

use super::{TaggedSlot, boxed_storage::box_tagged_slots};
use crate::collections::vec_support::{vec_push_reserved, vec_with_capacity};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::EMPTY;
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::cell::pcell_maybe_uninit::PointsTo;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type TaggedInitialization<T> = (Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>, ViewSeen);

pub(in crate::queues) closed spec fn initialized_tagged<T>(
    slots: Seq<TaggedSlot<T>>, init: Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>, view: ThreadView,
) -> bool {
    &&& forall|index: usize| #[trigger] init.contains_key(index) <==> index < slots.len()
    &&& forall|index: usize| index < slots.len() ==> {
        let (permission, tag, ready) = #[trigger] init[index];
        let slot = slots[index as int];
        &&& permission.id() == slot.value.id()
        &&& permission.is_uninit()
        &&& tag.loc() == slot.state.loc()
        &&& tag.hist().is_singleton(ready@.0, (EMPTY, ready@.1))
        &&& sees_latest(tag, ready@.1, ready@.0)
        &&& view.contains(ready@.1)
    }
}

} // verus!

#[verus_verify]
#[verus_spec(slots =>
    with -> initial: Tracked<(Map<usize, (PointsTo<T>, AtomicPointsTo<u8>, Ghost<(nat, ThreadView)>)>, ViewSeen)>
    ensures
        slots@.len() == len,
        allocated_capacity(slots) >= len,
        initialized_tagged(slots@, initial@.0, initial@.1@),
)]
fn allocate_tagged<T>(len: usize) -> Vec<TaggedSlot<T>> {
    let mut slots = vec_with_capacity(len);
    let mut index = 0;
    proof_decl! {
        let tracked mut initial = Map::tracked_empty();
        let tracked mut visible = ViewSeen::new();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= len, slots@.len() == index, allocated_capacity(slots) >= len,
            initialized_tagged(slots@, initial, visible@),
        decreases len - index
    ))]
    while index < len {
        proof_decl! {
            let ghost prior_slots = slots@;
            let ghost prior_init = initial;
            let ghost prior_view = visible@;
            let tracked permission;
            let tracked tag;
            let tracked seen;
            let ghost stamp;
        }
        let slot = {
            proof_with! { => (Tracked(permission), Tracked(tag), Tracked(seen), Ghost(stamp)) }
            TaggedSlot::initialize_payload()
        };
        vec_push_reserved(&mut slots, slot);
        verus_exec_expr! { proof {
            let ghost ready = seen@;
            initial.tracked_insert(index, (permission, tag, Ghost((stamp, ready))));
            visible = visible.join(seen);
            assert forall|i: usize| i < slots@.len() implies {
                let (perm, word, receipt) = #[trigger] initial[i];
                let slot = slots@[i as int];
                &&& perm.id() == slot.value.id()
                &&& perm.is_uninit()
                &&& word.loc() == slot.state.loc()
                &&& word.hist().is_singleton(receipt@.0, (EMPTY, receipt@.1))
                &&& sees_latest(word, receipt@.1, receipt@.0)
                &&& visible@.contains(receipt@.1)
            } by {
                if i != index {
                    assert(prior_init[i] == initial[i]);
                    assert(prior_slots[i as int] == slots@[i as int]);
                    assert(prior_view.contains(initial[i].2@.1));
                }
            };
        }}
        index += 1;
    }
    proof_with! { |= Tracked((initial, visible)) }
    slots
}

#[verus_verify]
#[verus_spec(out =>
    ensures out.0@.len() == len, initialized_tagged(out.0@, out.1@.0, out.1@.1@),
)]
pub(in crate::queues) fn boxed_tagged<T>(
    len: usize,
) -> (Box<[TaggedSlot<T>]>, Tracked<TaggedInitialization<T>>) {
    proof_decl! { let tracked initial; }
    let slots = {
        proof_with! { => Tracked(initial) }
        allocate_tagged(len)
    };
    let boxed = box_tagged_slots(slots);
    (boxed, verus_exec_expr! { Tracked(initial) })
}
