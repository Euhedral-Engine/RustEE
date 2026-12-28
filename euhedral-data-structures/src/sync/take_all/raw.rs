// verus: trusted
//! Rust reference handoff and the caller's unsafe intrusive-node obligations.

use super::head::Head;
use super::types::{EpochUse, LinkLease, StackAccess};
use super::{Link, Linked};
use core::ptr::NonNull;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::modes::tracked_swap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::links::owns_link;

verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
pub trait ExLinked: Sized {
    type ExternalTraitSpecificationFor: Linked;
    fn link(&self) -> &Link<Self>;
}

/// Enforces the four-byte node alignment requirement at compile time.
#[inline(always)]
#[verifier::external_body]
pub(super) fn assert_node_alignment<N>()
    opens_invariants none
    no_unwind
{
    const {
        assert!(
            core::mem::align_of::<N>() >= 4,
            "TakeAllStack nodes need at least four-byte alignment"
        )
    };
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

    pub closed spec fn access_id(&self) -> vstd::resource::Loc {
        self.head.access_id()
    }

    #[inline(always)]
    pub(super) fn finish(&mut self, Tracked(permit): Tracked<&mut StackAccess<'_>>)
        requires
            old(self).wf(), old(self).valid(),
            old(permit).busy(old(self).access_id(), old(self).ticket().key(), Set::empty()),
        ensures
            final(self).wf(), !final(self).valid(),
            final(permit).unchanged(*old(permit)),
            final(permit).ready(old(self).access_id()),
        opens_invariants [old(self).namespace()]
        no_unwind
    {
        let tracked ticket = self.epoch.borrow_mut().tracked_take();
        self.head.finish(Tracked(ticket), Tracked(permit));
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

/// Entering borrows the exact generation supplied by construction or checkout.
#[inline(always)]
pub(super) fn begin<'a, N>(
    head: &'a Head<N>, Tracked(permit): Tracked<&mut StackAccess<'_>>,
) -> ((access, seen): (Access<'a, N>, Tracked<ViewSeen>))
    requires head.wf(), old(permit).beginning(head.access_id()),
    ensures
        access.valid(),
        access.wf(),
        access.namespace() == head.namespace(),
        access.access_id() == head.access_id(),
        access.ticket().instance_id() == head.epoch_id(),
        access.ticket().value() == old(permit).publication(),
        seen@@.contains(access.ticket().value().publication_view),
        final(permit).began(*old(permit), access.ticket().key()),
    opens_invariants [head.namespace()]
    no_unwind
{
    let (Tracked(ticket), seen) = head.begin_access(Tracked(permit));
    proof { euhedral_weak_memory::thread_view::ThreadView::contains_refl(seen@@); }
    (Access { head, epoch: Tracked(Some(ticket)) }, seen)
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

} // verus!

impl<N> Drop for Access<'_, N> {
    #[inline(always)]
    fn drop(&mut self) {
        self.close();
    }
}
