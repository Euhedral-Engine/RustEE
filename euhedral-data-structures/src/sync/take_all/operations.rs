// verus: proven
//! Verified public operations for `TakeAllStack`.

#[cfg(verus_keep_ghost)]
use super::checked::HandedBack;
#[cfg(verus_keep_ghost)]
use super::checked::Refusal;
use super::checked::{self, Taken};
#[cfg(verus_keep_ghost)]
use super::epochs::version;
#[cfg(verus_keep_ghost)]
use super::head::FreshLink;
use super::head::Head;
#[cfg(verus_keep_ghost)]
use super::head_state::{pointer_origins, sealed_address};
#[cfg(verus_keep_ghost)]
use super::links::{next_pointer, owns_link};
#[cfg(verus_keep_ghost)]
use super::permission::Loans;
use super::raw;
#[cfg(verus_keep_ghost)]
use super::types::StackAccess;
#[cfg(verus_keep_ghost)]
use super::types::{Admission, EpochPublication, HeadRead, LinkLease, Seal, Winner};
use super::types::{Reset, SealAttempt};
use super::{Linked, Sealed, TakeAllStack};
use core::ptr::{self, NonNull};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::tokens::CountToken;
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

    /// A node still waiting to publish cannot be in the closed list.
    pub proof fn pending_at_close(
        tracked &self, tracked credit: OpenInvariantCredit,
        tracked access: &StackAccess<'_>, tracked fresh: &FreshLink<N>, tracked receipt: &Seal,
    )
        requires
            self.wf(), access.live(self.access_id()),
            fresh.registered(self.order_id()),
            receipt.instance_id() == self.order_id(),
            receipt.element().generation == access.publication().generation,
        ensures !receipt.element().pushed.contains(fresh.binding().node.addr()),
        opens_invariants [self.namespace()]
    {
        self.head.pending_at_close(credit, access, fresh, receipt);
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
            receipt.element().fields.dom().contains(admission.element().1),
            receipt.element().fields[admission.element().1] == admission.element().3,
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
            entry.element().0 == seal.element().generation,
            entry.element().1 == node.addr(), entry.element().2 == node@.provenance,
            pointer_origins(pointers, seal.element().origins),
        ensures
            seal.element().pushed.contains(node.addr()),
            pointers.dom().contains(node.addr()),
            pointers[node.addr()] == node,
            seal.element().fields.dom().contains(node.addr()),
            seal.element().fields[node.addr()] == entry.element().3,
    {
        super::handoff::winning_chain_contains(&self.head, entry, seal, pointers, node);
    }

    pub closed spec fn access_id(&self) -> vstd::resource::Loc { self.head.access_id() }

    pub open spec fn initial(&self, permit: StackAccess, view: ThreadView) -> bool {
        &&& permit.ready(self.access_id())
        &&& permit.is_owner()
        &&& permit.epoch_id() == self.epoch_id()
        &&& permit.issued() == 2
        &&& permit.exclusive()
        &&& permit.pushed().len() == 0
        &&& permit.snapshot().order.linked.is_empty()
        &&& permit.sealed().is_none()
        &&& permit.snapshot().tip == permit.publication().first_write
        &&& view == permit.publication().publication_view
        &&& self.sees(view, permit.snapshot().tip)
    }

    pub closed spec fn has_initial_access(&self) -> bool {
        self.initial_access@.is_some() && self.initial(self.initial_access@.unwrap().1, self.initial_access@.unwrap().0@)
    }

    pub proof fn take_initial_access(tracked &mut self)
        -> (tracked start: (ViewSeen, StackAccess<'static>))
        requires old(self).wf(), old(self).has_initial_access(),
        ensures
            final(self).wf(),
            final(self).access_id() == old(self).access_id(),
            !final(self).has_initial_access(),
            final(self).initial(start.1, start.0@),
    {
        self.initial_access.borrow_mut().tracked_take()
    }

    /// Reserves the identity of a live, unlinked node before it races to publish.
    pub proof fn prepare_push(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked access: &mut StackAccess<'_>,
        tracked lease: &LinkLease<N>,
    ) -> (tracked attempt: Option<FreshLink<N>>)
        requires
            self.wf(), old(access).ready(self.access_id()),
            owns_link(*lease), lease.0@.node.addr() >= 4,
        ensures
            final(access).unchanged(*old(access)),
            old(access).exclusive() && !old(access).pushed().contains(lease.0@.node.addr())
                && !old(access).snapshot().order.linked.contains(lease.0@.cell) ==> attempt.is_some(),
            attempt.is_some() ==> {
                &&& attempt.unwrap().binding() == lease.0@
                &&& attempt.unwrap().registered(self.order_id())
                &&& final(access).prepared(self.access_id(), (lease.0@.node.addr(), lease.0@.cell))
            },
            attempt.is_none() ==> *final(access) == *old(access),
        opens_invariants [self.namespace()]
    {
        self.head.reserve(credit, lease.0@, access)
    }

    /// Allows any number of concurrent borrowers to race to publish or take the list.
    pub proof fn share_access(
        tracked &self, tracked credit: OpenInvariantCredit, tracked access: StackAccess<'static>,
    ) -> (tracked shared: StackAccess<'static>)
        requires self.wf(), access.beginning(self.access_id()), access.is_owner(),
        ensures
            shared.beginning(self.access_id()),
            shared.available() == access.available(),
            shared.is_owner(),
            shared.epoch_id() == self.epoch_id(),
            shared.issued() == access.issued(),
            !shared.exclusive(),
            shared.publication() == access.publication(),
        opens_invariants [self.namespace()]
    {
        self.head.share(credit, access)
    }

    pub proof fn lend(tracked &self, tracked owner: &mut StackAccess<'static>, n: nat)
        -> (tracked loans: Loans)
        requires
            self.wf(), old(owner).beginning(self.access_id()), old(owner).is_owner(),
            !old(owner).exclusive(), old(owner).epoch_id() == self.epoch_id(),
        ensures
            final(owner).beginning(self.access_id()), final(owner).is_owner(), !final(owner).exclusive(),
            final(owner).available() == old(owner).available(),
            final(owner).publication() == old(owner).publication(),
            final(owner).epoch_id() == self.epoch_id(),
            final(owner).issued() == old(owner).issued() + 2 * n,
            loans.instance_id() == self.epoch_id(), loans.count() == 2 * n,
    {
        owner.lend(self.head.accounts(), n)
    }

    pub proof fn collect(
        tracked &self, tracked owner: &mut StackAccess<'static>, n: nat, tracked loans: Loans,
    )
        requires
            self.wf(), old(owner).beginning(self.access_id()), old(owner).is_owner(),
            !old(owner).exclusive(), old(owner).epoch_id() == self.epoch_id(),
            loans.instance_id() == self.epoch_id(), loans.count() == 2 * n,
            old(owner).issued() >= 2 + 2 * n,
        ensures
            final(owner).beginning(self.access_id()), final(owner).is_owner(), !final(owner).exclusive(),
            final(owner).available() == old(owner).available(),
            final(owner).publication() == old(owner).publication(),
            final(owner).epoch_id() == self.epoch_id(),
            final(owner).issued() + 2 * n == old(owner).issued(),
    {
        owner.collect(self.head.accounts(), n, loans);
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
    /// Tries to reserve an ordered, empty generation for checkout.
    #[inline]
    #[verus_spec(ready =>
        with Tracked(access): Tracked<StackAccess<'static>>, Tracked(done): Tracked<Option<&HandedBack>>
            -> retained: Tracked<Option<StackAccess<'static>>>
        requires self.wf(), access.ready(self.access_id()), access.is_owner(),
        ensures
            ready@.is_some() ==> {
                &&& ready@.unwrap().instance_id() == self.epoch_id()
                &&& ready@.unwrap().value().1 == view@@
                &&& ready@.unwrap().value().2 == access.publication().generation
                &&& access.issued() == 2
            },
            retained@ == if ready@.is_some() { None } else { Some(access) },
            access.issued() == 2 && done.is_some()
                && done.unwrap().run() == (self.order_id(), access.publication().generation)
                && self.sees(view@@, done.unwrap().stamp()) ==> ready@.is_some(),
            access.exclusive() && access.pushed().len() > 0 && (access.sealed().is_none()
                || done.is_none()) ==> ready@.is_none(),
            access.exclusive()
                && (access.pushed().len() == 0 || (access.sealed().is_some() && done.is_some()
                    && done.unwrap().run() == (self.order_id(), access.publication().generation)))
                && self.sees(view@@, access.snapshot().tip) ==> ready@.is_some(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub fn begin_reopen(&self, view: Tracked<&ViewSeen>) -> Tracked<Option<Reset>> {
        let _decision =
            verus_exec_expr! { self.head.begin_reopen(Tracked(access), view, Tracked(done)) };
        proof_decl! {
            let tracked token: Option<Reset>;
            let tracked retained: Option<StackAccess<'static>>;
        }
        proof! {
            let tracked outcome = _decision.get();
            if outcome.is_ok() {
                token = Some(outcome.tracked_unwrap());
                retained = None;
            } else {
                token = None;
                retained = Some(outcome.tracked_unwrap_err());
            }
        }
        let decision = verus_exec_expr! { Tracked(token) };
        proof_with! { |= Tracked(retained) }
        decision
    }

    /// Takes the exclusive reset right after the old users have returned the list.
    ///
    /// # Safety
    ///
    /// The caller supplies the ordered checkout described by `reopen`.
    #[doc(hidden)]
    #[inline(always)]
    #[verus_spec(reset =>
        with Tracked(access): Tracked<StackAccess<'static>>, Tracked(done): Tracked<Option<&HandedBack>>
        requires
            self.wf(), access.ready(self.access_id()), access.is_owner(), access.issued() == 2,
            (access.exclusive() && access.pushed().len() == 0 && self.sees(view@@, access.snapshot().tip))
                || (done.is_some() && done.unwrap().run() == (self.order_id(), access.publication().generation)
                    && self.sees(view@@, done.unwrap().stamp())),
        ensures
            reset@.instance_id() == self.epoch_id(),
            reset@.value().1 == view@@,
            reset@.value().2 == access.publication().generation,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub unsafe fn prepare_reopen(&self, view: Tracked<&ViewSeen>) -> Tracked<Reset> {
        let _decision =
            verus_exec_expr! { self.head.begin_reopen(Tracked(access), view, Tracked(done)) };
        verus_exec_expr! { Tracked(_decision.get().tracked_unwrap()) }
    }

    /// An open, empty stack.
    ///
    /// Node types need at least four-byte alignment. Use `#[repr(align(4))]` if the type
    /// does not already meet that requirement.
    #[verus_spec(stack =>
        with Ghost(namespace): Ghost<int>
            -> start: Tracked<(ViewSeen, StackAccess<'static>)>
        ensures
            stack.wf(),
            stack.namespace() == namespace,
            stack.initial(start@.1, start@.0@),
            start@.1.publication().generation == 0,
        opens_invariants none
        no_unwind
    )]
    pub fn new() -> Self {
        raw::assert_node_alignment::<N>();
        let (head, _view, _access) =
            verus_exec_expr! { Head::new(ptr::null_mut(), Ghost(namespace)) };
        proof_decl! { let tracked start = (_view.get(), _access.get()); }
        proof_with! { |= Tracked(start) }
        Self {
            head,
            initial_access: verus_exec_expr! { Tracked(None) },
        }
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
            -> outcome: Tracked<(Ghost<(nat, ThreadView, nat, EpochPublication)>, HeadRead, ViewSeen, StackAccess<'static>)>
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
            self.initial(outcome@.3, outcome@.2@),
            outcome@.3.publication() == outcome@.0@.3,
    )]
    pub unsafe fn reopen(&self) {
        let (_ordered, _written, _after, _access) = verus_exec_expr! {
            checked::reopen(&self.head, Tracked(reset), Tracked(seen))
        };
        proof_decl! {
            let tracked outcome = (_ordered, _written.get(), _after.get(), _access.get());
        }
        proof_with! { |= Tracked(outcome) }
        ()
    }

    /// Why the stack is sealed, if it is.
    #[verus_spec(reason =>
        with Tracked(prior): Tracked<Option<(ViewSeen, Seal)>>, Tracked(permit): Tracked<&mut StackAccess<'_>>
            -> outcome: Tracked<(HeadRead, Option<Seal>, Ghost<(EpochPublication, *mut N)>)>
        requires
            self.wf(),
            old(permit).ready(self.access_id()),
            prior.is_some() ==> {
                &&& prior.unwrap().1.instance_id() == self.order_id()
                &&& self.sees(prior.unwrap().0@, prior.unwrap().1.element().stamp)
            },
        ensures
            final(permit).ready(self.access_id()),
            final(permit).unchanged(*old(permit)),
            outcome@.2@.0 == old(permit).publication(),
            old(permit).exclusive() && old(permit).sealed().is_none() ==> reason.is_none(),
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
            checked::sealed(&self.head, Tracked(prior), Tracked(permit))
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
        with Tracked(lease): Tracked<LinkLease<N>>, Tracked(seen): Tracked<ViewSeen>, Tracked(fresh): Tracked<FreshLink<N>>, Tracked(permit): Tracked<&mut StackAccess<'_>>
            -> outcome: Tracked<(Option<Admission>, Option<Refusal<N>>, Ghost<(EpochPublication, bool)>)>
        requires
            self.wf(),
            if fresh.registered(self.order_id()) {
                old(permit).prepared(self.access_id(), (node.as_ptr().addr(), lease.0@.cell))
            } else {
                &&& old(permit).ready(self.access_id())
                &&& fresh.observed(self.order_id(), old(permit).publication().generation, fresh.stamp())
                &&& self.sees(seen@, fresh.stamp())
            },
            fresh.binding() == lease.0@,
            node.as_ptr().addr() >= 4,
            owns_link(lease),
            lease.0@.node == node.as_ptr(),
            seen@.contains(lease.1.0.thread_view()),
        ensures
            outcome@.2@.0 == old(permit).publication(),
            !fresh.registered(self.order_id()) ==> result.is_err() && !outcome@.2@.1,
            final(permit).ready(self.access_id()),
            final(permit).same_run(*old(permit)),
            old(permit).exclusive() ==> {
                &&& result.is_ok() == old(permit).sealed().is_none()
                &&& old(permit).sealed().is_some() && self.sees(seen@, old(permit).snapshot().tip) ==> !outcome@.2@.1
                &&& if result.is_ok() {
                    &&& final(permit).pushed() == old(permit).pushed().push(node.as_ptr().addr())
                    &&& final(permit).snapshot().order.linked == old(permit).snapshot().order.linked.insert(lease.0@.cell)
                    &&& final(permit).sealed().is_none()
                } else {
                    &&& Some(result.unwrap_err()) == old(permit).sealed()
                    &&& final(permit).unchanged(*old(permit))
                }
            },
            if result.is_ok() {
                &&& outcome@.0.is_some()
                &&& outcome@.1.is_none()
                &&& outcome@.2@.1
                &&& outcome@.0.unwrap().instance_id() == self.order_id()
                &&& outcome@.0.unwrap().element() == (
                    outcome@.2@.0.generation, node.as_ptr().addr(), node.as_ptr()@.provenance, lease.0@.cell,
                )
            } else {
                let (receipt, returned, after) = outcome@.1.unwrap();
                &&& outcome@.0.is_none()
                &&& outcome@.1.is_some()
                &&& receipt.instance_id() == self.order_id()
                &&& receipt.element().generation == outcome@.2@.0.generation
                &&& receipt.element().reason == result.unwrap_err()
                &&& fresh.registered(self.order_id()) ==> !receipt.element().pushed.contains(node.as_ptr().addr())
                &&& receipt.element().stamp > outcome@.2@.0.first_write
                &&& owns_link(returned)
                &&& returned.0 == lease.0
                &&& next_pointer(returned) == next_pointer(lease)
                &&& after@.contains(returned.1.0.thread_view())
                &&& !outcome@.2@.1 ==> returned == lease
            },
        opens_invariants any
    )]
    pub unsafe fn push(&self, node: NonNull<N>) -> Result<(), Sealed> {
        // SAFETY: the caller supplies the live node's exclusive link lease, view, and push freshness.
        let (result, _pushed, _refusal, _attempted) = verus_exec_expr! {
            unsafe { checked::push(&self.head, node, Tracked(lease), Tracked(seen), Tracked(fresh), Tracked(permit)) }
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
        with Tracked(permit): Tracked<&mut StackAccess<'_>> -> outcome: Tracked<(Seal, Option<Winner>, Ghost<EpochPublication>, ViewSeen)>
        requires self.wf(), old(permit).ready(self.access_id()),
        ensures
            outcome@.2@ == old(permit).publication(),
            final(permit).ready(self.access_id()),
            final(permit).same_run(*old(permit)),
            old(permit).exclusive() ==> {
                &&& outcome@.1.is_some() == old(permit).sealed().is_none()
                &&& final(permit).sealed() == Some(outcome@.0.element().reason)
                &&& final(permit).pushed() == old(permit).pushed()
                &&& outcome@.1.is_some() ==> {
                    &&& taken.order() == old(permit).pushed()
                    &&& forall|address| #[trigger] taken.order().to_set().contains(address)
                        ==> old(permit).snapshot().order.linked.contains(taken.link_binding(address).cell)
                    &&& final(permit).snapshot().tip == outcome@.0.element().stamp
                }
                &&& outcome@.1.is_none() ==> final(permit).unchanged(*old(permit))
                &&& outcome@.1.is_none() ==> old(permit).sealed() == Some(outcome@.0.element().reason)
            },
            taken.valid(),
            taken.winning_run() == if outcome@.1.is_some() {
                Some((self.order_id(), outcome@.2@.generation))
            } else { None },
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
                &&& forall|address| #[trigger] taken.order().to_set().contains(address) ==> {
                    &&& outcome@.0.element().fields.dom().contains(address)
                    &&& taken.link_binding(address).cell == outcome@.0.element().fields[address]
                }
            } else {
                &&& taken.order().len() == 0
            },
    )]
    pub fn seal(&self, sealed: Sealed) -> Taken<N> {
        let (taken, _receipt, _winner, _epoch, _seen) = verus_exec_expr! { checked::seal(&self.head, sealed, self.head.begin_seal(), Tracked(permit)) };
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
            stack.has_initial_access(),
    )]
    fn default() -> Self {
        proof_decl! { let tracked start: (ViewSeen, StackAccess<'static>); }
        #[allow(unused_mut, reason = "only the erased access right changes")]
        let mut stack = {
            proof_with! { Ghost(0) => Tracked(start) }
            Self::new()
        };
        proof! { *stack.initial_access.borrow_mut() = Some(start); }
        stack
    }
}
