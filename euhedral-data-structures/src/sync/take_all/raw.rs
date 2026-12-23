// verus: trusted
//! Rust reference handoff and the caller's unsafe intrusive-node obligations.

use super::head::Head;
use super::types::{EpochUse, LinkLease, Offer, Reset};
use super::{Link, Linked};
use core::ptr::NonNull;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::links::owns_link;
use super::types::LinkBinding;

verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExLinked: Sized {
    type ExternalTraitSpecificationFor: Linked;
}

/// One push's right to reserve its link: `incoming_link` mints one per call and `reserve` consumes it,
/// so no lease is offered twice by one push.
#[verifier::reject_recursive_types(N)]
pub(super) tracked struct FreshLink<N> {
    ghost binding: LinkBinding<N>,
}

impl<N> FreshLink<N> {
    pub closed spec fn binding(self) -> LinkBinding<N> {
        self.binding
    }
}

#[verifier::reject_recursive_types(N)]
pub(super) struct Access<'a, N> {
    head: &'a Head<N>,
    #[allow(dead_code, reason = "epoch custody is erased")]
    epoch: Tracked<Option<EpochUse>>,
}

impl<'a, N> Access<'a, N> {
    pub closed spec fn valid(&self) -> bool {
        self.epoch@.is_some()
    }

    pub closed spec fn wf(&self) -> bool {
        self.head.wf() && (self.valid() ==> self.ticket().instance_id() == self.head.epoch_id())
    }

    pub closed spec fn ticket(&self) -> EpochUse {
        self.epoch@.unwrap()
    }

    pub closed spec fn namespace(&self) -> int {
        self.head.namespace()
    }

    #[inline(always)]
    pub(super) fn epoch(&self) -> (ticket: Tracked<&EpochUse>)
        requires self.valid(),
        ensures *ticket@ == self.ticket(),
        opens_invariants none
        no_unwind
    {
        Tracked(self.epoch.borrow().tracked_borrow())
    }

    #[inline(always)]
    pub(super) fn close(&mut self)
        requires old(self).wf(),
        ensures final(self).wf(), !final(self).valid(),
        opens_invariants [old(self).namespace()]
        no_unwind
    {
        let tracked mut ticket = None;
        proof { tracked_swap(self.epoch.borrow_mut(), &mut ticket); }
        self.head.finish_access(Tracked(ticket));
    }
}

/// The live reference was acquired after initialization or an ordered reopen.
#[inline(always)]
#[verifier::external_body]
pub(super) fn begin<N>(head: &Head<N>) -> ((access, seen): (Access<'_, N>, Tracked<ViewSeen>))
    requires head.wf(),
    ensures
        access.valid(),
        access.wf(),
        access.namespace() == head.namespace(),
        access.ticket().instance_id() == head.epoch_id(),
        seen@@.contains(access.ticket().value().publication_view),
    opens_invariants [head.namespace()]
    no_unwind
{
    let Tracked(seen) = Tracked::<ViewSeen>::assume_new();
    let epoch = head.begin_access(Tracked(&seen));
    (Access { head, epoch }, Tracked(seen))
}

/// The caller owns this node's stable link and has seen its last private write.
#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn incoming_link<N: Linked>(node: NonNull<N>)
    -> ((lease, seen, fresh): (Tracked<LinkLease<N>>, Tracked<ViewSeen>, Tracked<FreshLink<N>>))
    ensures
        owns_link(lease@),
        lease@.0@.node == node.as_ptr(),
        fresh@.binding() == lease@.0@,
        seen@@.contains(lease@.1.thread_view()),
    opens_invariants none
    no_unwind
{
    let _ = node;
    (Tracked::assume_new(), Tracked::assume_new(), Tracked::assume_new())
}

/// The lease keeps the node's link alive and identifies the same cell used by its push.
/// The caller's `Linked` implementation can open invariants and unwind.
#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn borrow_link<'a, N: Linked>(
    node: NonNull<N>,
    Tracked(lease): Tracked<&LinkLease<N>>,
) -> (link: &'a Link<N>)
    requires owns_link(*lease), lease.0@.node == node.as_ptr(),
    ensures link.id() == lease.0@.cell,
    opens_invariants any
{
    // SAFETY: the push caller keeps the accepted node alive until the seal hands it back.
    unsafe { node.as_ref().link() }
}

/// The unsafe push contract gives the link no other owner; the right is spent by this reservation.
#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn reserve<N>(
    head: &Head<N>,
    Tracked(epoch): Tracked<&EpochUse>,
    Tracked(lease): Tracked<&LinkLease<N>>,
    Tracked(fresh): Tracked<FreshLink<N>>,
) -> (offer: Tracked<Offer>)
    requires
        fresh.binding() == lease.0@,
        head.wf(),
        epoch.instance_id() == head.epoch_id(),
        owns_link(*lease),
        lease.0@.node.addr() >= 4,
    ensures
        offer@.instance_id() == head.order_id(),
        offer@.element() == (lease.0@.node.addr(), lease.0@.cell),
    opens_invariants [head.namespace()]
    no_unwind
{
    let Tracked(offer) = head.reserve(Ghost(lease.0@), Tracked(epoch));
    Tracked(offer.tracked_unwrap())
}

/// The reopen caller has exclusive access to the empty head after earlier accesses.
#[inline(always)]
#[verifier::external_body]
pub(super) unsafe fn ready_to_reopen<N>(head: &Head<N>) -> ((reset, seen): (Tracked<Reset>, Tracked<ViewSeen>))
    requires head.wf(),
    ensures reset@.instance_id() == head.epoch_id(), reset@.value().1 == seen@@,
    opens_invariants [head.namespace()]
    no_unwind
{
    let Tracked(seen) = Tracked::<ViewSeen>::assume_new();
    let Tracked(reset) = head.begin_reopen(Tracked(&seen));
    (Tracked(reset.tracked_unwrap()), Tracked(seen))
}

} // verus!

impl<N> Drop for Access<'_, N> {
    #[inline(always)]
    fn drop(&mut self) {
        self.close();
    }
}
