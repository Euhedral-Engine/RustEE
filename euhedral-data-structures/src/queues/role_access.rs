// verus: proven
//! Single-role flags and the rights transferred through them.

use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::consumer_claim::{Claim, QueueClaim};

#[cfg(verus_keep_ghost)]
use super::consumer_claim::claim_namespace;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicHistory, StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

verus! {

#[repr(transparent)]
pub(super) struct RoleFlag(QueueClaim);

#[allow(dead_code, reason = "only proofs can read the role witness")]
pub(super) tracked struct RoleRight {
    ghost cell: CellId,
    tracked claim: Claim,
}

impl RoleRight {
    pub(super) closed spec fn matches(&self, flag: &RoleFlag) -> bool {
        self.cell == flag.loc() && self.claim.id() == flag.id() && self.claim@.1
    }

    pub(super) closed spec fn required_view(&self) -> ThreadView {
        self.claim@.2
    }

    pub(super) closed spec fn stamp(&self) -> nat {
        self.claim@.0
    }

    /// Carry the right alongside a live handle through an ordered handoff.
    pub(super) proof fn park(tracked self, tracked view: ViewSeen)
        -> (tracked out: (ViewAt<Self>, ViewSeen))
        requires view@.contains(self.required_view()),
        ensures
            out.0.value() == self,
            out.0.thread_view().contains(self.required_view()),
            out.1@ == out.0.thread_view(),
    {
        let tracked (parked, after) = ViewAt::new_incl(self, view);
        ThreadView::contains_trans(parked.thread_view(), view@, self.required_view());
        (parked, after)
    }

    pub(super) proof fn resume(tracked parked: ViewAt<Self>, tracked view: ViewSeen)
        -> (tracked right: Self)
        requires view@.contains(parked.thread_view()),
        ensures right == parked.value(),
    {
        parked.into_inner(view)
    }
}

type InitialRole = (Tracked<Option<RoleRight>>, Tracked<ViewSeen>);

impl RoleFlag {
    pub(super) closed spec fn id(&self) -> Loc { self.0.id() }

    pub(super) closed spec fn loc(&self) -> CellId { self.0.loc() }

    pub(super) closed spec fn namespace(&self) -> int { self.0.namespace() }

    #[inline(always)]
    fn new(held: bool) -> ((flag, initialized): (Self, InitialRole))
        ensures
            flag.namespace() == claim_namespace(),
            initialized_for(&flag, initialized, held),
    {
        let (claim, Tracked(initial), seen) = QueueClaim::initialize(held);
        let tracked right = if held {
            Some(RoleRight { cell: claim.loc(), claim: initial.tracked_unwrap() })
        } else {
            None
        };
        (Self(claim), (Tracked(right), seen))
    }
}

pub(super) open spec fn initialized_for(flag: &RoleFlag, initial: InitialRole, held: bool) -> bool {
    &&& held == initial.0@.is_some()
    &&& held ==> initial.0@.unwrap().matches(flag)
    &&& held ==> initial.1@@.contains(initial.0@.unwrap().required_view())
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

    pub(super) fn new(producer_held: bool, consumer_held: bool)
        -> ((flags, initial): (Self, (InitialRole, InitialRole)))
        ensures
            flags.producer_flag().namespace() == claim_namespace(),
            flags.consumer_flag().namespace() == claim_namespace(),
            initialized_for(&flags.producer_flag(), initial.0, producer_held),
            initialized_for(&flags.consumer_flag(), initial.1, consumer_held),
    {
        let (producer, producer_initial) = RoleFlag::new(producer_held);
        let (consumer, consumer_initial) = RoleFlag::new(consumer_held);
        (Self { producer, consumer }, (producer_initial, consumer_initial))
    }
}

/// A strong checkout that reads the latest free Release succeeds.
pub(super) proof fn checkout_reading_free_release(
    acquired: bool, observation: (UpdateData, AtomicHistory<bool>), release: StoreData,
)
    requires
        observation.0.weak == Some(false),
        observation.0.load_timestamp == release.timestamp,
        observation.0.load_message_view == release.message_view,
        observation.1.is_max_timestamp(release.timestamp),
        release.order == Ordering::Release,
        observation.1.get(release.timestamp) == Some((false, release.message_view)),
        observation.1.get(observation.0.load_timestamp) == Some((!acquired, observation.0.load_message_view)),
    ensures acquired,
{}

} // verus!

#[verus_verify]
impl RoleFlag {
    #[inline]
    #[verus_spec(acquired =>
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(live): Tracked<Option<&RoleRight>>
            -> acquired_role: (Tracked<Option<RoleRight>>, Ghost<(UpdateData, AtomicHistory<bool>)>)
        requires live matches Some(right) ==> right.matches(self),
        ensures
            acquired == acquired_role.0@.is_some(),
            live.is_some() ==> !acquired,
            acquired ==> acquired_role.0@.unwrap().matches(self),
            acquired ==> acquired_role.0@.unwrap().stamp() == acquired_role.1@.0.load_timestamp + 1,
            acquired ==> final(view)@.contains(acquired_role.0@.unwrap().required_view()),
            acquired ==> final(view)@.contains(acquired_role.1@.0.load_message_view),
            acquired_role.1@.0.success_order == Ordering::Acquire,
            acquired_role.1@.0.failure_order == Some(Ordering::Relaxed),
            acquired_role.1@.0.weak == Some(false),
            acquired_role.1@.1.get(acquired_role.1@.0.load_timestamp)
                == Some((!acquired, acquired_role.1@.0.load_message_view)),
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_take(&self) -> bool {
        proof_decl! {
            let tracked held = match live {
                Some(right) => Some(&right.claim),
                None => None,
            };
        }
        let (acquired, _claim, _receipt) = verus_exec_expr! {
            self.0.try_acquire(Tracked(view), Tracked(held))
        };
        proof_decl! {
            let tracked right = if acquired {
                Some(RoleRight { cell: self.loc(), claim: _claim.get().tracked_unwrap() })
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(right), _receipt) }
        acquired
    }

    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the role witnesses to the return"
    )]
    #[verus_spec(
        with Tracked(right): Tracked<RoleRight>, Tracked(view): Tracked<&mut ViewSeen>
            -> released: Ghost<StoreData>
        requires right.matches(self), old(view)@.contains(right.required_view()),
        ensures
            released@.order == Ordering::Release,
            released@.timestamp > right.stamp(),
            released@.message_view == final(view)@,
            final(view)@.contains(old(view)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn release(&self) {
        let _released = verus_exec_expr! { self.0.release(Tracked(right.claim), Tracked(view)) };
        proof_with! { |= _released }
        ()
    }
}
