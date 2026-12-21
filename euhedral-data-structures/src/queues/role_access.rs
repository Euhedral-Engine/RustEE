// verus: proven
//! The native single-role flags and their atomic access contracts.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakBool};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    StoreData, UpdateData, group_view_history, store_release, update_fail, update_success,
};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;

#[cfg(verus_keep_ghost)]
use super::consumer_claim::closed_free_messages;

verus! {

broadcast use group_view_history;

type InitialRole = (Tracked<AtomicPointsTo<bool>>, Tracked<ViewSeen>, Ghost<nat>);

#[repr(transparent)]
pub(super) struct RoleFlag(PAtomicWeakBool);

impl RoleFlag {
    pub(super) closed spec fn loc(&self) -> CellId { self.0.loc() }
}

#[repr(C)]
pub(super) struct RoleFlags {
    producer: RoleFlag,
    consumer: RoleFlag,
}

impl RoleFlags {
    pub(super) closed spec fn producer_flag(&self) -> RoleFlag { self.producer }

    pub(super) closed spec fn consumer_flag(&self) -> RoleFlag { self.consumer }

    #[inline]
    pub(super) fn producer(&self) -> (flag: &RoleFlag)
        ensures *flag == self.producer_flag(),
        opens_invariants none
        no_unwind
    {
        &self.producer
    }

    #[inline]
    pub(super) fn consumer(&self) -> (flag: &RoleFlag)
        ensures *flag == self.consumer_flag(),
        opens_invariants none
        no_unwind
    {
        &self.consumer
    }
}

pub(super) open spec fn initialized(flag: RoleFlag, role: InitialRole, held: bool) -> bool {
    &&& role.0@.loc() == flag.loc()
    &&& role.0@.hist().is_singleton(role.2@, (held, role.1@@))
    &&& role.0@.get_timestamp(role.1@@) == Some(role.2@)
}

impl RoleFlags {
    pub(super) fn new(producer_held: bool, consumer_held: bool)
        -> ((flags, initial): (Self, (InitialRole, InitialRole)))
        ensures
            initialized(flags.producer_flag(), initial.0, producer_held),
            initialized(flags.consumer_flag(), initial.1, consumer_held),
    {
        let (producer, producer_initial) = RoleFlag::new(producer_held);
        let (consumer, consumer_initial) = RoleFlag::new(consumer_held);
        (Self { producer, consumer }, (producer_initial, consumer_initial))
    }
}

impl RoleFlag {
    fn new(held: bool) -> ((flag, initial): (Self, InitialRole))
        ensures initialized(flag, initial, held),
    {
        let (atomic, points, seen, stamp) = PAtomicWeakBool::new(held);
        (Self(atomic), (points, seen, stamp))
    }
}

} // verus!

#[verus_verify]
impl RoleFlag {
    #[inline]
    #[verus_spec(acquired =>
        with Tracked(points): Tracked<&mut AtomicPointsTo<bool>>, Tracked(seen): Tracked<&mut ViewSeen>,
            Ghost(latest): Ghost<nat> -> exchange: Ghost<UpdateData>
        requires
            old(points).loc() == self.loc(),
            old(points).hist().is_max_timestamp(latest),
            closed_free_messages(old(points).hist(), latest),
        ensures
            exchange@.success_order == Ordering::Acquire,
            exchange@.failure_order == Some(Ordering::Relaxed),
            exchange@.weak == Some(false),
            acquired ==> exchange@.load_timestamp == latest,
            acquired ==> final(seen)@.contains(exchange@.load_message_view),
            acquired ==> final(points).hist().is_max_timestamp(latest + 1),
            acquired ==> closed_free_messages(final(points).hist(), latest + 1),
            acquired ==>
                update_success(*old(points), *final(points), old(seen)@, final(seen)@,
                    false, true, Ordering::Acquire, exchange@),
            !acquired ==>
                update_fail(*old(points), *final(points), old(seen)@, final(seen)@,
                    true, Ordering::Relaxed, exchange@),
            old(points).hist().get_value(latest) == Some(true) ==> !acquired,
            old(points).hist().get_value(latest) == Some(false)
                && old(points).get_timestamp(old(seen)@).is_some()
                && latest <= old(points).get_timestamp(old(seen)@).unwrap() ==> acquired,
        opens_invariants none
        no_unwind
    )]
    #[allow(
        clippy::redundant_pattern_matching,
        reason = "Verus has no empty invariant mask for Result::is_ok"
    )]
    pub(super) fn try_take(&self) -> bool {
        proof_decl! { let ghost before = *points; let ghost seen_before = seen@; }
        let (outcome, _exchange) = verus_exec_expr! {
            self.0.compare_exchange(
                false, true, Ordering::Acquire, Ordering::Relaxed, Tracked(seen), Tracked(points),
            )
        };
        let acquired = matches!(outcome, Ok(_));
        proof! {
            if acquired {
                assert(before.hist().get_value(_exchange@.load_timestamp) == Some(false));
                assert(!before.hist().contains_timestamp(_exchange@.load_timestamp + 1));
                assert(_exchange@.load_timestamp == latest);
                assert forall|stamp: nat| #[trigger] points.hist().contains_timestamp(stamp)
                    implies stamp <= latest + 1 by {
                    if stamp != latest + 1 {
                        assert(before.hist().contains_timestamp(stamp));
                    }
                }
                assert forall|at: nat| #[trigger] points.hist().get_value(at) == Some(false)
                    && at != latest + 1 implies points.hist().contains_timestamp(at + 1) by {
                    assert(before.hist().get_value(at) == Some(false));
                    if at != latest {
                        assert(before.hist().contains_timestamp(at + 1));
                    }
                }
            } else if before.hist().get_value(latest) == Some(false)
                && before.get_timestamp(seen_before).is_some()
                && latest <= before.get_timestamp(seen_before).unwrap()
            {
                assert(before.hist().get_value(_exchange@.load_timestamp) == Some(true));
                assert(latest <= _exchange@.load_timestamp <= latest);
                assert(false);
            }
        }
        proof_with! { |= _exchange }
        acquired
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns the role release receipt with unit"
    )]
    #[verus_spec(
        with Tracked(points): Tracked<&mut AtomicPointsTo<bool>>, Tracked(seen): Tracked<&mut ViewSeen>,
            Ghost(latest): Ghost<nat> -> released: Ghost<StoreData>
        requires
            old(points).loc() == self.loc(),
            old(points).hist().is_max_timestamp(latest),
            old(points).hist().get_value(latest) == Some(true),
            old(points).get_timestamp(old(seen)@).is_some(),
            latest <= old(points).get_timestamp(old(seen)@).unwrap(),
            closed_free_messages(old(points).hist(), latest),
        ensures
            released@.order == Ordering::Release,
            released@.timestamp > latest,
            store_release(*old(points), *final(points), old(seen)@, final(seen)@,
                false, released@.timestamp, released@.message_view),
            final(points).hist().is_max_timestamp(released@.timestamp),
            closed_free_messages(final(points).hist(), released@.timestamp),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn release(&self) {
        proof_decl! { let ghost before = *points; }
        let _released = verus_exec_expr! {
            self.0.store(false, Ordering::Release, Tracked(seen), Tracked(points))
        };
        proof! {
            assert(latest < _released@.timestamp);
            assert forall|stamp: nat| #[trigger] points.hist().contains_timestamp(stamp)
                implies stamp <= _released@.timestamp by {
                if stamp != _released@.timestamp {
                    assert(before.hist().contains_timestamp(stamp));
                }
            }
            assert forall|at: nat| #[trigger] points.hist().get_value(at) == Some(false)
                && at != _released@.timestamp implies points.hist().contains_timestamp(at + 1) by {
                assert(before.hist().get_value(at) == Some(false));
                assert(at != latest);
                assert(before.hist().contains_timestamp(at + 1));
            }
        }
        proof_with! { |= _released }
        ()
    }
}
