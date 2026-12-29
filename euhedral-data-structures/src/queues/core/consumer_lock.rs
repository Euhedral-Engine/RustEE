// verus: proven
//! Verified release exit for unwind-safe multi-consumer lock guards.

use super::trusted_drop::forget_consumer_lock;
use crate::queues::consumer_claim::{Checkout, ConsumerLock, FlagReleased};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{ConsumerRight, belongs_to};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

/// Releases an active consumer lock on the normal path, advancing `view` to the release message view.
#[inline(always)]
pub(in crate::queues) fn finish_consumer_lock_with_view(
    mut lock: ConsumerLock<'_>,
    Tracked(view): Tracked<&mut ViewSeen>,
    Tracked(exclusive): Tracked<&mut Option<Checkout>>,
) -> (released: Tracked<FlagReleased>)
    requires
        *old(exclusive) matches Some(pass) ==> lock.reader_role()
            && pass.id() == lock.checkout_id() && pass@.is_none(),
        lock.active(),
        lock.held_right() matches Some(right) && old(view)@ == right.1@,
    ensures
        final(exclusive).is_some() == old(exclusive).is_some(),
        *final(exclusive) matches Some(pass) ==> pass.id() == lock.checkout_id()
            && pass@ == Some((released@.store().timestamp, final(view)@)),
        final(view)@.contains(old(view)@),
        final(view)@ == released@.store().message_view,
        released@.flag() == lock.id(),
        released@.cell() == lock.flag_cell(),
        released@.history() == lock.release_history(),
        released@.monotonic() == lock.monotonic_reader(),
        lock.held_right() matches Some(right) ==> {
            &&& released@.accounts_from(right.0@.5)
            &&& released@.store().message_view.contains(right.1@)
            &&& released@.spsc_progress() == match right.2 {
                Some(lease) => Some((
                    lease.physical()@.published,
                    lease.physical()@.front_parked,
                    lease.physical()@.front_parked || lease.physical()@.republished,
                )),
                None => None,
            }
        },
    opens_invariants [lock.namespace()]
    no_unwind
{
    let released = lock.release_with_view(Tracked(view), Tracked(exclusive));
    forget_consumer_lock(lock);
    released
}

/// Releases an active consumer lock on the normal path and suppresses its unwind destructor.
#[inline(always)]
pub(in crate::queues) fn finish_consumer_lock(mut lock: ConsumerLock<'_>) -> (released: Tracked<FlagReleased>)
    requires lock.active(),
    ensures
        released@.flag() == lock.id(),
        released@.cell() == lock.flag_cell(),
        released@.history() == lock.release_history(),
        released@.monotonic() == lock.monotonic_reader(),
        lock.held_right() matches Some(right) ==> {
            &&& released@.accounts_from(right.0@.5)
            &&& released@.store().message_view.contains(right.1@)
            &&& released@.spsc_progress() == match right.2 {
                Some(lease) => Some((
                    lease.physical()@.published,
                    lease.physical()@.front_parked,
                    lease.physical()@.front_parked || lease.physical()@.republished,
                )),
                None => None,
            }
        },
    opens_invariants [lock.namespace()]
    no_unwind
{
    let released = lock.release();
    forget_consumer_lock(lock);
    released
}

} // verus!

/// Extracts the ghost `ConsumerRight` from an active lock guard with zero native code.
#[verus_verify]
#[inline(always)]
#[allow(
    dead_code,
    clippy::unused_unit,
    reason = "Verus returns the erased consumer right"
)]
#[verus_spec(
    with -> right: Tracked<ConsumerRight>
    requires
        old(lock).active(),
    ensures
        Some(right@) == old(lock).held_right(),
        belongs_to(right@, old(lock).id()),
        final(lock).flag_cell() == old(lock).flag_cell(),
        final(lock).id() == old(lock).id(),
        final(lock).namespace() == old(lock).namespace(),
        final(lock).release_history() == old(lock).release_history(),
        final(lock).monotonic_reader() == old(lock).monotonic_reader(),
        !final(lock).active(),
    opens_invariants none
    no_unwind
)]
pub(in crate::queues) fn take_consumer_right(lock: &mut ConsumerLock<'_>) {
    let _taken = verus_exec_expr! { lock.take_right() };
    proof_with! { |= _taken }
    ()
}

/// Restores `right` into `lock` and releases the lock on the normal path, advancing `view`.
#[verus_verify]
#[inline(always)]
#[allow(
    clippy::unused_unit,
    reason = "Verus returns the erased release receipt"
)]
#[verus_spec(
    with Tracked(right): Tracked<ConsumerRight>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(exclusive): Tracked<&mut Option<Checkout>>
        -> released: Tracked<FlagReleased>
    requires
        *old(exclusive) matches Some(pass) ==> lock.reader_role()
            && pass.id() == lock.checkout_id() && pass@.is_none(),
        !lock.active(),
        belongs_to(right, lock.id()),
        old(view)@ == right.1@,
    ensures
        final(exclusive).is_some() == old(exclusive).is_some(),
        *final(exclusive) matches Some(pass) ==> pass.id() == lock.checkout_id()
            && pass@ == Some((released@.store().timestamp, final(view)@)),
        final(view)@.contains(old(view)@),
        final(view)@ == released@.store().message_view,
        released@.flag() == lock.id(),
        released@.cell() == lock.flag_cell(),
        released@.history() == lock.release_history(),
        released@.monotonic() == lock.monotonic_reader(),
        released@.accounts_from(right.0@.5),
        released@.store().message_view.contains(right.1@),
        released@.spsc_progress() == match right.2 {
            Some(lease) => Some((
                lease.physical()@.published,
                lease.physical()@.front_parked,
                lease.physical()@.front_parked || lease.physical()@.republished,
            )),
            None => None,
        },
    opens_invariants [lock.namespace()]
    no_unwind
)]
pub(in crate::queues) fn finish_consumer_lock_with_right(mut lock: ConsumerLock<'_>) {
    verus_exec_expr! { lock.put_right(Tracked(right)) };
    let _released = verus_exec_expr! { finish_consumer_lock_with_view(lock, Tracked(&mut *view), Tracked(exclusive)) };
    proof_with! { |= _released }
    ()
}
