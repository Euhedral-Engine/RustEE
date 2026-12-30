// verus: proven
//! Demand is unsigned. Only the padded atomic's storage uses a signed word.

use euhedral_data_structures::atomics::PaddedAtomicLong;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::atomics::{UpdateWitness, WordCursors};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::update_success;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::contracts::accounting::updated;

#[verus_spec(total =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
        -> change: Ghost<(i64, i64, ThreadView, UpdateWitness<i64>)>
    requires word.key().ready(*old(cursors), old(view)@),
    ensures
        word.key().ready(*final(cursors), final(view)@),
        final(view)@.contains(old(view)@),
        word.key().observed(*old(cursors), change@.0),
        word.key().wrote(*old(cursors), *final(cursors), change@.1),
        change@.3.0.loc() == word.location(),
        change@.3.2.success_order == Ordering::SeqCst,
        change@.3.2.failure_order == Some(Ordering::SeqCst),
        update_success(change@.3.0, change@.3.1, change@.2, final(view)@,
            change@.0, change@.1, Ordering::SeqCst, change@.3.2),
        total == change@.1 as u64,
        updated(ADD, change@.0, amount, change@.1),
)]
#[inline]
pub(super) fn adjust<const ADD: bool>(word: &PaddedAtomicLong, amount: u64) -> u64 {
    let update = verus_exec_expr! {
        |word: i64| -> (next: i64)
            ensures updated(ADD, word, amount, next),
        {
            let current = word as u64;
            let result = if ADD {
                current.saturating_add(amount)
            } else {
                current.saturating_sub(amount)
            };
            proof { assert((result as i64) as u64 == result) by(bit_vector); }
            result as i64
        }
    };
    proof_decl! { let ghost receipt; }
    let result = {
        proof_with! { Tracked(view), Tracked(cursors) => Ghost(receipt) }
        word.update_and_get(update)
    };
    proof_decl! { let ghost effect = (receipt.previous, receipt.next, receipt.before_exchange, receipt.exchange); }
    proof_with! { |= Ghost(effect) }
    result as u64
}

#[verus_spec(total =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>
    requires word.key().ready(*old(cursors), old(view)@),
    ensures
        complete ==> total == 0 && *final(view) == *old(view),
        !complete ==> word.key().observed(*old(cursors), total as i64),
        word.key().ready(*final(cursors), final(view)@),
        *final(cursors) == *old(cursors),
)]
#[inline]
pub(super) fn outstanding(word: &PaddedAtomicLong, complete: bool) -> u64 {
    if complete {
        return 0;
    }
    let current = {
        proof_with! { Tracked(view), Tracked(cursors) => _ }
        word.get_acquire()
    };
    proof! { assert((current as u64) as i64 == current) by(bit_vector); }
    current as u64
}

use euhedral_data_structures::atomics::Leaving;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::atomics::{CountMachine, LeavingHandle};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;

verus! { broadcast use group_thread_view_axioms; }

/// A receiver may unwind after any handoff. Debit exactly what its guard holds.
#[verus_spec(remaining =>
    with Tracked(view): Tracked<&mut ViewSeen>, Tracked(cursors): Tracked<&mut WordCursors<i64>>,
        Tracked(handle): Tracked<&mut LeavingHandle>
        -> receipt: (Tracked<CountMachine::left>, Ghost<(i64, i64)>)
    requires word.key().ready(*old(cursors), old(view)@),
        pushed.wf(), old(handle).id() == pushed.handle_id(),
    ensures
        final(view)@.contains(old(view)@),
        word.key().ready(*final(cursors), final(view)@),
        word.key().observed(*old(cursors), receipt.1@.0),
        word.key().wrote(*old(cursors), *final(cursors), receipt.1@.1),
        remaining == receipt.1@.1 as u64,
        updated(false, receipt.1@.0, old(handle)@.0, receipt.1@.1),
        receipt.0@.count() == old(handle)@.0,
        receipt.0@.instance_id() == pushed.id(),
        final(handle).id() == old(handle).id(), final(handle)@.0 == 0,
)]
#[inline]
pub(super) fn settle(word: &PaddedAtomicLong, pushed: &Leaving<'_>) -> u64 {
    let delivered = {
        proof_with! { Tracked(&*handle) }
        pushed.held()
    };
    proof_decl! { let ghost effect; let tracked left; }
    let remaining = {
        proof_with! { Tracked(&mut *view), Tracked(cursors) => Ghost(effect) }
        adjust::<false>(word, delivered)
    };
    proof_decl! { let ghost adjusted = view@; }
    proof_with! { Tracked(&mut *view), Tracked(handle) => Tracked(left) }
    pushed.leave_now();
    proof! { word.key().preserve(*cursors, *cursors, adjusted, view@); }
    proof_decl! { let ghost words = (effect.0, effect.1); }
    proof_with! { |= (Tracked(left), Ghost(words)) }
    remaining
}
