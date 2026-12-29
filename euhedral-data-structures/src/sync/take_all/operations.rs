// verus: proven
//! Verified public operations for `TakeAllStack`.

#[cfg(verus_keep_ghost)]
use super::checked::Refusal;
use super::checked::{self, Taken};
#[cfg(verus_keep_ghost)]
use super::epochs::version;
use super::head::Head;
#[cfg(verus_keep_ghost)]
use super::head_state::{pointer_origins, sealed_address};
#[cfg(verus_keep_ghost)]
use super::links::{next_pointer, owns_link};
use super::raw;
#[cfg(verus_keep_ghost)]
use super::raw::FreshLink;
#[cfg(verus_keep_ghost)]
use super::types::{Admission, EpochPublication, HeadRead, LinkLease, Seal, Winner};
use super::types::{Reset, SealAttempt};
use super::{Linked, Sealed, TakeAllStack};
use core::ptr::{self, NonNull};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

impl<N: Linked> TakeAllStack<N> {
    pub closed spec fn wf(&self) -> bool {
        self.head.wf() && self.head.null() == ptr::null_mut::<N>()
    }

    pub closed spec fn epoch_id(&self) -> InstanceId {
        self.head.epoch_id()
    }

    pub closed spec fn versions_id(&self) -> InstanceId {
        self.head.versions_id()
    }

    pub closed spec fn order_id(&self) -> InstanceId {
        self.head.order_id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.head.namespace()
    }

    pub closed spec fn sees(&self, view: ThreadView, stamp: nat) -> bool {
        self.head.sees(view, stamp)
    }

    pub proof fn seen_monotonic(&self, earlier: ThreadView, later: ThreadView, stamp: nat)
        requires self.sees(earlier, stamp), later.contains(earlier),
        ensures self.sees(later, stamp),
    {
        self.head.seen_monotonic(earlier, later, stamp);
    }

    pub proof fn admission_in_seal(
        tracked &self,
        tracked admission: &Admission,
        tracked receipt: &Seal,
    )
        requires
            self.wf(),
            admission.instance_id() == self.order_id(),
            receipt.instance_id() == self.order_id(),
            admission.element().0 == receipt.element().generation,
        ensures
            receipt.element().pushed.contains(admission.element().1),
            receipt.element().origins.dom().contains(admission.element().1),
            receipt.element().origins[admission.element().1] == admission.element().2,
    {
        self.head.admission_in_seal(admission, receipt);
    }

    pub proof fn same_seal(tracked &self, tracked first: &Seal, tracked second: &Seal)
        requires
            self.wf(),
            first.instance_id() == self.order_id(),
            second.instance_id() == self.order_id(),
            first.element().generation == second.element().generation,
        ensures first.element() == second.element(),
    {
        self.head.same_seal(first, second);
    }

    pub proof fn winning_chain_contains(
        tracked &self,
        tracked entry: &Admission,
        tracked seal: &Seal,
        pointers: Map<usize, *mut N>,
        node: *mut N,
    )
        requires
            self.wf(),
            entry.instance_id() == self.order_id(),
            seal.instance_id() == self.order_id(),
            entry.element() == (seal.element().generation, node.addr(), node@.provenance),
            pointer_origins(pointers, seal.element().origins),
        ensures
            seal.element().pushed.contains(node.addr()),
            pointers.dom().contains(node.addr()),
            pointers[node.addr()] == node,
    {
        super::handoff::winning_chain_contains(&self.head, entry, seal, pointers, node);
    }

    #[inline]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn begin_reopen(&self, Tracked(view): Tracked<&ViewSeen>) -> (ready: Tracked<Option<Reset>>)
        requires self.wf(),
        ensures ready@.is_some() ==> {
            &&& ready@.unwrap().instance_id() == self.epoch_id()
            &&& ready@.unwrap().value().1 == view@
        },
        opens_invariants [self.namespace()]
        no_unwind
    {
        self.head.begin_reopen(Tracked(view))
    }

    /// Discharges the `unsafe` exclusive-quiescence precondition for [`reopen`](Self::reopen) at
    /// `view`.
    #[doc(hidden)]
    #[inline(always)]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub unsafe fn prepare_reopen(
        &self,
        Tracked(view): Tracked<&ViewSeen>,
    ) -> (reset: Tracked<Reset>)
        requires self.wf(),
        ensures
            reset@.instance_id() == self.epoch_id(),
            reset@.value().1 == view@,
        opens_invariants [self.namespace()]
        no_unwind
    {
        // SAFETY: caller upholds `reopen`'s exclusive-quiescence contract at `view`.
        unsafe { raw::freeze_for_reopen(&self.head, Tracked(view)) }
    }

    #[inline(always)]
    #[allow(dead_code, reason = "exposed to verified callers in Verus builds")]
    pub fn begin_seal(&self) -> (attempt: Tracked<SealAttempt>)
        requires self.wf(),
        ensures attempt@.instance_id() == self.order_id(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        self.head.begin_seal()
    }
}

} // verus!

#[verus_verify]
impl<N: Linked> TakeAllStack<N> {
    /// An open, empty stack.
    ///
    /// Node types need at least four-byte alignment. Use `#[repr(align(4))]` if the type
    /// does not already meet that requirement.
    #[verus_spec(stack =>
        with Ghost(namespace): Ghost<int>
            -> view: Tracked<ViewSeen>
        ensures
            stack.wf(),
            stack.namespace() == namespace,
        opens_invariants none
        no_unwind
    )]
    pub fn new() -> Self {
        raw::assert_node_alignment::<N>();
        let (head, _view) = verus_exec_expr! { Head::new(ptr::null_mut(), Ghost(namespace)) };
        proof_with! { |= _view }
        Self { head }
    }

    /// Opens the stack again, empty.
    ///
    /// # Safety
    ///
    /// The stack is empty. All earlier uses of the stack happen before this call, and this call
    /// happens before any later use. If a seal took a list, its nodes must have been handed back.
    #[allow(
        clippy::unused_unit,
        reason = "Verus attaches the reopen receipts to the unit return"
    )]
    #[verus_spec(_ =>
        with Tracked(reset): Tracked<Reset>, Tracked(seen): Tracked<ViewSeen>
            -> outcome: Tracked<(Ghost<(nat, ThreadView, nat, EpochPublication)>, HeadRead, ViewSeen)>
        requires
            self.wf(),
            reset.instance_id() == self.epoch_id(),
            reset.value().1 == seen@,
        ensures
            (outcome@.0@.0, outcome@.0@.1, outcome@.0@.2) == reset.value(),
            outcome@.0@.3.generation == outcome@.0@.2 + 1,
            outcome@.0@.0 < outcome@.0@.3.first_write,
            outcome@.0@.3.publication_view.contains(outcome@.0@.1),
            outcome@.1.instance_id() == self.versions_id(),
            outcome@.1.element() == version(outcome@.0@.3.first_write, ptr::null_mut::<N>()),
            outcome@.2@ == outcome@.0@.3.publication_view,
    )]
    pub unsafe fn reopen(&self) {
        let (_ordered, _written, _after) = verus_exec_expr! {
            checked::reopen(&self.head, Tracked(reset), Tracked(seen))
        };
        proof_decl! {
            let tracked outcome = (_ordered, _written.get(), _after.get());
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }

    /// Why the stack is sealed, if it is.
    #[verus_spec(reason =>
        with Tracked(prior): Tracked<Option<(ViewSeen, Seal)>>
            -> outcome: Tracked<(HeadRead, Option<Seal>, Ghost<(EpochPublication, *mut N)>)>
        requires
            self.wf(),
            prior.is_some() ==> {
                &&& prior.unwrap().1.instance_id() == self.order_id()
                &&& self.sees(prior.unwrap().0@, prior.unwrap().1.element().stamp)
            },
        ensures
            outcome@.0.instance_id() == self.versions_id(),
            outcome@.0.element() == version(outcome@.0.element().stamp, outcome@.2@.1),
            outcome@.2@.0.first_write <= outcome@.0.element().stamp,
            prior.is_some() && prior.unwrap().1.element().generation == outcome@.2@.0.generation ==> {
                &&& reason == Some(prior.unwrap().1.element().reason)
                &&& outcome@.0.element().stamp == prior.unwrap().1.element().stamp
            },
            if reason.is_some() {
                &&& outcome@.1.is_some()
                &&& outcome@.1.unwrap().instance_id() == self.order_id()
                &&& outcome@.1.unwrap().element().generation == outcome@.2@.0.generation
                &&& outcome@.1.unwrap().element().reason == reason.unwrap()
                &&& outcome@.1.unwrap().element().stamp == outcome@.0.element().stamp
                &&& outcome@.2@.1.addr() == sealed_address(reason.unwrap())
            } else {
                &&& outcome@.1.is_none()
                &&& (outcome@.2@.1.addr() == 0 || outcome@.2@.1.addr() >= 4)
            },
    )]
    pub fn sealed(&self) -> Option<Sealed> {
        let (reason, _read, _receipt, _observed) = verus_exec_expr! {
            checked::sealed(&self.head, Tracked(prior))
        };
        proof_decl! {
            let tracked outcome = (_read.get(), _receipt.get(), _observed);
        }
        proof_with! { |= Tracked(outcome) }
        reason
    }

    /// Pushes `node`, or returns why the stack is sealed and leaves the node untouched.
    ///
    /// # Safety
    ///
    /// `node` is valid, is in no stack, and has no other outstanding push. It stays valid and in
    /// place until this call refuses it or a seal yields it. These handoffs order exclusive link
    /// access before, during, and after the stack owns the node.
    #[verus_spec(result =>
        with Tracked(lease): Tracked<LinkLease<N>>, Tracked(seen): Tracked<ViewSeen>, Tracked(fresh): Tracked<FreshLink<N>>
            -> outcome: Tracked<(Option<Admission>, Option<Refusal<N>>, Ghost<(EpochPublication, bool)>)>
        requires
            self.wf(),
            fresh.binding() == lease.0@,
            node.as_ptr().addr() >= 4,
            owns_link(lease),
            lease.0@.node == node.as_ptr(),
            seen@.contains(lease.1.thread_view()),
        ensures
            if result.is_ok() {
                &&& outcome@.0.is_some()
                &&& outcome@.1.is_none()
                &&& outcome@.2@.1
                &&& outcome@.0.unwrap().instance_id() == self.order_id()
                &&& outcome@.0.unwrap().element() == (outcome@.2@.0.generation, node.as_ptr().addr(), node.as_ptr()@.provenance)
            } else {
                let (receipt, returned, after) = outcome@.1.unwrap();
                &&& outcome@.0.is_none()
                &&& outcome@.1.is_some()
                &&& receipt.instance_id() == self.order_id()
                &&& receipt.element().generation == outcome@.2@.0.generation
                &&& receipt.element().reason == result.unwrap_err()
                &&& receipt.element().stamp > outcome@.2@.0.first_write
                &&& owns_link(returned)
                &&& returned.0 == lease.0
                &&& next_pointer(returned) == next_pointer(lease)
                &&& after@.contains(returned.1.thread_view())
                &&& !outcome@.2@.1 ==> returned == lease
            },
        opens_invariants any
    )]
    pub unsafe fn push(&self, node: NonNull<N>) -> Result<(), Sealed> {
        // SAFETY: the caller supplies the live node's exclusive link lease, view, and push freshness.
        let (result, _pushed, _refusal, _attempted) = verus_exec_expr! {
            unsafe { checked::push(&self.head, node, Tracked(lease), Tracked(seen), Tracked(fresh)) }
        };
        proof_decl! {
            let tracked outcome = (_pushed.get(), _refusal.get(), _attempted);
        }
        proof_with! { |= Tracked(outcome) }
        result
    }

    /// Seals the stack and takes everything pushed so far, newest first. A stack that is sealed already stays as it
    /// was and yields nothing: the sealing that came first wins.
    #[verus_spec(taken =>
        with -> outcome: Tracked<(Seal, Option<Winner>, Ghost<EpochPublication>, ViewSeen)>
        requires self.wf(),
        ensures
            taken.valid(),
            outcome@.0.instance_id() == self.order_id(),
            outcome@.0.element().generation == outcome@.2@.generation,
            outcome@.0.element().stamp > outcome@.2@.first_write,
            self.sees(outcome@.3@, outcome@.0.element().stamp),
            if outcome@.1.is_some() {
                &&& outcome@.1.unwrap().instance_id() == self.order_id()
                &&& outcome@.1.unwrap().element() == outcome@.0.element().generation
                &&& outcome@.0.element().reason == sealed
                &&& taken.order() == outcome@.0.element().pushed
                &&& taken.order().no_duplicates()
                &&& pointer_origins(taken.pointers(), outcome@.0.element().origins)
            } else {
                &&& taken.order().len() == 0
            },
    )]
    pub fn seal(&self, sealed: Sealed) -> Taken<N> {
        let (taken, _receipt, _winner, _epoch, _seen) =
            checked::seal(&self.head, sealed, self.head.begin_seal());
        proof_decl! {
            let tracked outcome = (_receipt.get(), _winner.get(), _epoch, _seen.get());
        }
        proof_with! { |= Tracked(outcome) }
        taken
    }
}

#[verus_verify]
impl<N: Linked> Default for TakeAllStack<N> {
    #[verus_spec(stack =>
        ensures
            stack.wf(),
            stack.namespace() == 0,
    )]
    fn default() -> Self {
        proof_decl! {
            let tracked _view: ViewSeen;
        }
        proof_with! { Ghost(0) => Tracked(_view) }
        Self::new()
    }
}

#[allow(
    dead_code,
    reason = "checks public TakeAllStack, Link, and Taken contracts end-to-end"
)]
#[verus_verify]
#[verus_spec(
    requires node.as_ptr().addr() >= 4,
    opens_invariants any
)]
unsafe fn check_public_stack<N: Linked>(node: NonNull<N>) {
    proof! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
    }
    proof_decl! {
        let tracked link_created: (crate::sync::owned::OwnedPermission<super::LinkWord<N>>, ViewSeen);
    }
    let _link = {
        proof_with! { => Tracked(link_created) }
        super::Link::<N>::new()
    };
    proof_decl! {
        let tracked (perm, link_seen) = link_created;
        let tracked lease: LinkLease<N> = _link.bind_lease(node.as_ptr(), perm);
        let tracked fresh: FreshLink<N> = FreshLink::new(&lease);
    }
    proof! {
        ThreadView::contains_refl(link_seen@);
        assert(owns_link(lease));
        assert(next_pointer(lease) == ptr::null_mut::<N>());
    }
    proof_decl! {
        let tracked _init_view: ViewSeen;
    }
    let stack = {
        proof_with! { Ghost(0) => Tracked(_init_view) }
        TakeAllStack::<N>::new()
    };
    proof_decl! {
        let tracked push_outcome: (Option<Admission>, Option<Refusal<N>>, Ghost<(EpochPublication, bool)>);
    }
    // SAFETY: caller supplies a live, 4-byte aligned node not currently in any stack.
    let _pushed = unsafe {
        proof_with! { Tracked(lease), Tracked(link_seen), Tracked(fresh) => Tracked(push_outcome) }
        stack.push(node)
    };
    proof_decl! {
        let tracked seal_outcome: (Seal, Option<Winner>, Ghost<EpochPublication>, ViewSeen);
    }
    let mut taken = {
        proof_with! { => Tracked(seal_outcome) }
        stack.seal(Sealed::Delivered)
    };
    let _yielded = taken.next();
    proof_decl! {
        let tracked (seal_rec, _seal_win, seal_epoch, seal_view) = seal_outcome;
        let tracked sealed_outcome: (HeadRead, Option<Seal>, Ghost<(EpochPublication, *mut N)>);
        let tracked prior_seal = seal_rec.clone();
        let tracked reopen_view = seal_view;
    }
    let _observed = {
        proof_with! { Tracked(Some((seal_view, prior_seal))) => Tracked(sealed_outcome) }
        stack.sealed()
    };
    proof! {
        if _pushed.is_ok() && push_outcome.2@.0.generation == seal_epoch@.generation {
            let tracked admission = push_outcome.0.tracked_unwrap();
            stack.admission_in_seal(&admission, &seal_rec);
            assert(seal_rec.element().pushed.contains(node.as_ptr().addr()));
        }
    }
    // SAFETY: exclusive quiescence for reopen is discharged via `prepare_reopen`.
    let _reset = verus_exec_expr! { unsafe { stack.prepare_reopen(Tracked(&reopen_view)) } };
    proof_decl! {
        let tracked reopen_outcome: (Ghost<(nat, ThreadView, nat, EpochPublication)>, HeadRead, ViewSeen);
    }
    // SAFETY: caller ensures the stack is empty and quiescent across reopen.
    unsafe {
        proof_with! { _reset, Tracked(reopen_view) => Tracked(reopen_outcome) }
        stack.reopen();
    }
    proof! {
        assert(reopen_outcome.0@.3.generation == reopen_outcome.0@.2 + 1);
        assert(reopen_outcome.1.element() == version(reopen_outcome.0@.3.first_write, ptr::null_mut::<N>()));
    }
}
