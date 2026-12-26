// verus: proven
//! Publishes links, takes a generation and advances its owned intrusive list.

use super::head::Head;
use super::types::{
    Admission, EpochPublication, HeadRead, LinkLease, Reset, Seal, SealAttempt, TakenLinks, Winner,
};
use super::{Linked, Sealed, raw, sealed_by, sentinel};
use core::ptr::{self, NonNull};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::epochs::version;
#[cfg(verus_keep_ghost)]
use super::head_state::pointer_origins;
#[cfg(verus_keep_ghost)]
use super::links::{chain_matches, entry_matches, next_pointer, owns_link, remove_last_link};
#[cfg(verus_keep_ghost)]
use super::types::LinkBinding;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;

#[cfg(verus_keep_ghost)]
use vstd::tokens::UniqueElementToken;

verus! {

pub type Refusal<N> = (Seal, LinkLease<N>, ViewSeen);
pub(super) type PushOutcome<N> = (
    Result<(), Sealed>, Tracked<Option<Admission>>, Tracked<Option<Refusal<N>>>,
    Ghost<(EpochPublication, bool)>,
);
pub(super) type SealOutcome<N> = (Taken<N>, Tracked<Seal>, Tracked<Option<Winner>>, Ghost<EpochPublication>, Tracked<ViewSeen>);
type NextOutcome<N> = (Option<NonNull<N>>, Tracked<Option<(LinkLease<N>, ViewSeen)>>);
pub(super) type SealedObservation<N> = (
    Option<Sealed>, Tracked<HeadRead>, Tracked<Option<Seal>>, Ghost<(EpochPublication, *mut N)>,
);
pub(super) type ReopenOutcome = (Ghost<(nat, ThreadView, nat, EpochPublication)>, Tracked<HeadRead>, Tracked<ViewSeen>);

#[repr(transparent)]
#[verifier::reject_recursive_types(N)]
struct TakenCustody<N>(Tracked<Option<TakenLinks<N>>>);

#[verifier::reject_recursive_types(N)]
struct TakenState<N: Linked> {
    next: *mut N,
    #[allow(dead_code, reason = "only the proof reads the chain leases")]
    links: TakenCustody<N>,
}

#[verifier::reject_recursive_types(N)]
#[must_use = "the nodes taken are lost if the list is not iterated"]
pub struct Taken<N: Linked> {
    state: TakenState<N>,
}

impl<N: Linked> TakenState<N> {
    closed spec fn valid(&self) -> bool {
        let (order, pointers) = self.links.0@.unwrap().0@;
        &&& self.links.0@.is_some()
        &&& order.no_duplicates()
        &&& order.to_set().subset_of(pointers.dom())
        &&& chain_matches(self.links.0@.unwrap().1, order, pointers, ptr::null_mut(), self.links.0@.unwrap().2@)
        &&& if order.len() == 0 {
            self.next == ptr::null_mut()
        } else {
            &&& self.next == pointers[order.last()]
            &&& self.next.addr() == order.last()
            &&& self.next.addr() >= 4
        }
    }

    closed spec fn order(&self) -> Seq<usize> {
        self.links.0@.unwrap().0@.0
    }

    closed spec fn pointers(&self) -> Map<usize, *mut N> {
        self.links.0@.unwrap().0@.1
    }

    closed spec fn cursor(&self) -> *mut N {
        self.next
    }

    closed spec fn link_binding(&self, address: usize) -> LinkBinding<N> {
        self.links.0@.unwrap().1[address].0@
    }

    #[inline]
    fn advance(&mut self, node: NonNull<N>, link: &super::Link<N>) -> ((out, handed_back): NextOutcome<N>)
        requires
            old(self).valid(),
            old(self).order().len() > 0,
            node.as_ptr() == old(self).cursor(),
            link.id() == old(self).link_binding(old(self).order().last()).cell,
        ensures
            final(self).valid(),
            final(self).pointers() == old(self).pointers(),
            out == Some(node),
            handed_back@.is_some(),
            old(self).pointers().dom().contains(old(self).order().last()),
            node.as_ptr() == old(self).pointers()[old(self).order().last()],
            owns_link(handed_back@.unwrap().0),
            handed_back@.unwrap().0.0@ == old(self).link_binding(old(self).order().last()),
            handed_back@.unwrap().0.0@.node == node.as_ptr(),
            handed_back@.unwrap().1@.contains(handed_back@.unwrap().0.1.thread_view()),
            final(self).order() == old(self).order().drop_last(),
        no_unwind
    {
        broadcast use vstd::seq_lib::group_seq_properties;
        let ghost (order, pointers) = self.links.0@.unwrap().0@;
        let ghost address = order.last();
        proof {
            let (facts, chain, ready) = self.links.0@.unwrap();
            assert(entry_matches(chain, facts@.0, order.len() - 1, pointers, ptr::null_mut(), ready@));
            assert(chain.dom().contains(address));
        }
        let tracked (facts, mut leases, view) = self.links.0.borrow_mut().tracked_take();
        let tracked permission = leases.tracked_remove(address);
        // SAFETY: The head's seal acquired the link publication and this call holds the lease.
        let (next, Tracked(handed_back), Tracked(after)) = unsafe { link.read_link(Tracked(permission), Tracked(view)) };
        proof {
            ThreadView::contains_refl(after@);
            assert(handed_back.0@ == old(self).link_binding(address));
            assert(handed_back.0@.node == node.as_ptr());
            remove_last_link(old(self).links.0@.unwrap().1, order, pointers, ptr::null_mut(), view@);
            super::links::chain_visible_at(leases, order.drop_last(), pointers, ptr::null_mut(), view@, after@);
            let kept = order.drop_last();
            assert(kept.to_set().subset_of(order.to_set()));
            if kept.len() > 0 {
                assert(kept.contains(kept.last()));
                assert(pointers.dom().contains(kept.last()));
                assert(entry_matches(leases, kept, kept.len() - 1, pointers, ptr::null_mut(), after@));
                assert(next == pointers[kept.last()]);
            }
        }
        self.next = next;
        self.links = TakenCustody(Tracked(Some((Ghost((order.drop_last(), pointers)), leases, after))));
        (Some(node), Tracked(Some((handed_back, after))))
    }
}

impl<N: Linked> Taken<N> {
    #[verifier::type_invariant]
    closed spec fn invariant(&self) -> bool {
        self.state.valid()
    }

    pub closed spec fn valid(&self) -> bool {
        self.state.valid()
    }

    pub closed spec fn order(&self) -> Seq<usize> {
        self.state.order()
    }

    pub closed spec fn pointers(&self) -> Map<usize, *mut N> {
        self.state.pointers()
    }

    pub closed spec fn cursor(&self) -> *mut N {
        self.state.cursor()
    }

    pub closed spec fn link_binding(&self, address: usize) -> LinkBinding<N> {
        self.state.link_binding(address)
    }

    #[inline]
    fn empty(Tracked(view): Tracked<euhedral_weak_memory::thread_view::ViewSeen>) -> (list: Self)
        ensures list.valid(), list.order().len() == 0,
    {
        let tracked links = (Ghost((Seq::empty(), Map::empty())), Map::tracked_empty(), view);
        Self { state: TakenState { next: ptr::null_mut(), links: TakenCustody(Tracked(Some(links))) } }
    }

    #[inline]
    pub fn next_owned(&mut self) -> ((node, handed_back): NextOutcome<N>)
        ensures
            final(self).valid(),
            final(self).pointers() == old(self).pointers(),
            if old(self).order().len() > 0 {
                &&& node.is_some()
                &&& handed_back@.is_some()
                &&& node.unwrap().as_ptr() == old(self).cursor()
                &&& old(self).pointers().dom().contains(old(self).order().last())
                &&& node.unwrap().as_ptr() == old(self).pointers()[old(self).order().last()]
                &&& owns_link(handed_back@.unwrap().0)
                &&& handed_back@.unwrap().0.0@ == old(self).link_binding(old(self).order().last())
                &&& handed_back@.unwrap().0.0@.node == node.unwrap().as_ptr()
                &&& handed_back@.unwrap().1@.contains(handed_back@.unwrap().0.1.thread_view())
                &&& final(self).order() == old(self).order().drop_last()
            } else {
                &&& node.is_none()
                &&& handed_back@.is_none()
                &&& final(self).order() == old(self).order()
            },
        opens_invariants any
    {
        proof { use_type_invariant(&*self); }
        let Some(node) = NonNull::new(self.state.next) else {
            return (None, Tracked(None));
        };
        let ghost (order, pointers) = self.state.links.0@.unwrap().0@;
        let ghost address = order.last();
        proof {
            assert(order.len() > 0);
            let (facts, chain, ready) = self.state.links.0@.unwrap();
            assert(entry_matches(chain, facts@.0, order.len() - 1, pointers, ptr::null_mut(), ready@));
            assert(chain.dom().contains(address));
        }
        // SAFETY: The winning seal gave this caller the list and the node stays valid until yielded.
        let link = unsafe {
            raw::borrow_link(node, Tracked(self.state.links.0.borrow().tracked_borrow().1.tracked_borrow(address)))
        };
        self.state.advance(node, link)
    }
}

impl<N: Linked> Iterator for Taken<N> {
    type Item = NonNull<N>;

    #[inline]
    fn next(&mut self) -> (node: Option<NonNull<N>>)
        ensures
            final(self).valid(),
            final(self).pointers() == old(self).pointers(),
            if old(self).order().len() > 0 {
                &&& node.is_some()
                &&& node.unwrap().as_ptr() == old(self).cursor()
                &&& old(self).pointers().dom().contains(old(self).order().last())
                &&& node.unwrap().as_ptr() == old(self).pointers()[old(self).order().last()]
                &&& final(self).order() == old(self).order().drop_last()
            } else {
                &&& node.is_none()
                &&& final(self).order() == old(self).order()
            },
    {
        self.next_owned().0
    }
}

#[inline]
pub(super) fn sealed<N>(head: &Head<N>, Tracked(prior): Tracked<Option<(ViewSeen, Seal)>>)
    -> ((reason, read, receipt, observed): SealedObservation<N>)
    requires
        head.wf(),
        prior.is_some() ==> {
            &&& prior.unwrap().1.instance_id() == head.order_id()
            &&& head.sees(prior.unwrap().0@, prior.unwrap().1.element().stamp)
        },

    ensures
        read@.instance_id() == head.versions_id(),
        read@.element() == version(read@.element().stamp, observed@.1),
        observed@.0.first_write <= read@.element().stamp,
        prior.is_some() && prior.unwrap().1.element().generation == observed@.0.generation ==> {
            &&& reason == Some(prior.unwrap().1.element().reason)
            &&& read@.element().stamp == prior.unwrap().1.element().stamp
        },
        if reason.is_some() {
            &&& receipt@.is_some()
            &&& receipt@.unwrap().instance_id() == head.order_id()
            &&& receipt@.unwrap().element().generation == observed@.0.generation
            &&& receipt@.unwrap().element().reason == reason.unwrap()
            &&& receipt@.unwrap().element().stamp == read@.element().stamp
            &&& observed@.1.addr() == super::head_state::sealed_address(reason.unwrap())
        } else {
            &&& receipt@.is_none()
            &&& (observed@.1.addr() == 0 || observed@.1.addr() >= 4)
        },
{
    broadcast use group_thread_view_axioms;
    let (mut access, Tracked(mut view)) = raw::begin(head);
    let epoch = access.epoch();
    let ghost publication = epoch@.value();
    let tracked mut held = None;
    proof {
        if prior.is_some() {
            let tracked (earlier, seal) = prior.tracked_unwrap();
            let ghost before = view@;
            view = view.join(earlier);
            head.seen_monotonic(earlier@, view@, seal.element().stamp);
            ThreadView::contains_trans(view@, before, publication.publication_view);
            held = Some(seal);
        }
    }
    let tracked known = if held.is_some() { Some(held.tracked_borrow()) } else { None };
    let ((current, read), receipt) = head.load(epoch, Tracked(&mut view), Tracked(known));
    access.close();
    (sealed_by(current), read, receipt, Ghost((publication, current)))
}

#[inline]
pub(super) fn reopen<N>(
    head: &Head<N>, reset: Tracked<Reset>, old_view: Tracked<ViewSeen>,
) -> ((ordered, written, seen): ReopenOutcome)
    requires
        head.wf(),
        head.null() == ptr::null_mut::<N>(),
        reset@.instance_id() == head.epoch_id(),
        reset@.value().1 == old_view@@,
    ensures
        (ordered@.0, ordered@.1, ordered@.2) == reset@.value(),
        ordered@.3.generation == ordered@.2 + 1,
        ordered@.0 < ordered@.3.first_write,
        ordered@.3.publication_view.contains(ordered@.1),
        written@.instance_id() == head.versions_id(),
        written@.element() == version(ordered@.3.first_write, head.null()),
        seen@@ == ordered@.3.publication_view,
{
    let ghost (tip, ordered, generation) = reset@.value();
    let Tracked(mut view) = old_view;
    let (Ghost(publication), written) = head.reopen(ptr::null_mut(), reset, Tracked(&mut view));
    (Ghost((tip, ordered, generation, publication)), written, Tracked(view))
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(super) unsafe fn push<N: Linked>(
    head: &Head<N>, node: NonNull<N>, initial: Tracked<LinkLease<N>>, Tracked(caller): Tracked<ViewSeen>,
    fresh: Tracked<raw::FreshLink<N>>,
) -> ((result, pushed, refusal, attempted): PushOutcome<N>)
    requires
        head.wf(),
        fresh@.binding() == initial@.0@,
        node.as_ptr().addr() >= 4,
        owns_link(initial@),
        initial@.0@.node == node.as_ptr(),
        caller@.contains(initial@.1.thread_view()),
    ensures
        if result.is_ok() {
            &&& pushed@.is_some()
            &&& refusal@.is_none()
            &&& attempted@.1
            &&& pushed@.unwrap().instance_id() == head.order_id()
            &&& pushed@.unwrap().element() == (attempted@.0.generation, node.as_ptr().addr(), node.as_ptr()@.provenance)
        } else {
            let (receipt, returned, seen) = refusal@.unwrap();
            &&& pushed@.is_none()
            &&& refusal@.is_some()
            &&& receipt.instance_id() == head.order_id()
            &&& receipt.element().generation == attempted@.0.generation
            &&& receipt.element().reason == result.unwrap_err()
            &&& receipt.element().stamp > attempted@.0.first_write
            &&& owns_link(returned)
            &&& returned.0 == initial@.0
            &&& next_pointer(returned) == next_pointer(initial@)
            &&& seen@.contains(returned.1.thread_view())
            &&& !attempted@.1 ==> returned == initial@
        },
    opens_invariants any
{
    broadcast use group_thread_view_axioms;
    let (mut access, Tracked(mut view)) = raw::begin(head);
    let epoch = access.epoch();
    let ghost publication = epoch@.value();
    proof { view = view.join(caller); }
    let (mut source, Tracked(early_seal)) = head.load(epoch, Tracked(&mut view), Tracked(None));
    if let Some(reason) = sealed_by(source.0) {
        let tracked receipt = early_seal.tracked_unwrap();
        access.close();
        return (Err(reason), Tracked(None), Tracked(Some((receipt, initial.get(), view))), Ghost((publication, false)));
    }
    // SAFETY: The caller's lease keeps the node and its stable link alive.
    let link = unsafe { raw::borrow_link(node, Tracked(initial.borrow())) };
    // SAFETY: The newly acquired lease is private to this push.
    let (saved, mut lease, Tracked(saved_view)) = unsafe { link.read_link(initial, Tracked(view)) };
    proof {
        ThreadView::contains_trans(saved_view@, view@, epoch@.value().publication_view);
        view = saved_view;
    }
    // SAFETY: The push caller's unique link cannot be reserved by another submission.
    let mut _offer = unsafe { raw::reserve(head, epoch, Tracked(lease.borrow()), fresh) };
    loop
        invariant
            head.wf(),
            access.valid(),
            access.wf(),
            epoch@.instance_id() == head.epoch_id(),
            publication == epoch@.value(),
            view@.contains(epoch@.value().publication_view),
            source.1@.instance_id() == head.versions_id(),
            source.1@.element() == super::epochs::version(source.1@.element().stamp, source.0),
            epoch@.value().first_write <= source.1@.element().stamp,
            source.0.addr() == 0 || source.0.addr() >= 4,
            owns_link(lease@),
            lease@.0 == initial@.0,
            saved == next_pointer(initial@),
            lease@.0@.node == node.as_ptr(),
            lease@.0@.cell == link.id(),
            view@.contains(lease@.1.thread_view()),
            _offer@.instance_id() == head.order_id(),
            _offer@.element() == (node.as_ptr().addr(), link.id()),
    {
        // SAFETY: The link is exclusively owned until the CAS publishes it.
        let (_written, Tracked(after_write)) = unsafe { link.write_link(source.0, lease, Tracked(view)) };
        proof {
            ThreadView::contains_trans(after_write@, view@, epoch@.value().publication_view);
            view = after_write;
            assert(owns_link(_written@));
            assert(_written@.0@.node == node.as_ptr());
            assert(_written@.0@.cell == link.id());
            assert(next_pointer(_written@) == source.0);
            assert(view@ == _written@.1.thread_view());
            ThreadView::contains_refl(view@);
            assert(_offer@.instance_id() == head.order_id());
            assert(_offer@.element() == (node.as_ptr().addr(), _written@.0@.cell));
        }
        let tracked request = Some((_offer.get(), _written.get()));
        let ghost prior = view@;
        let (result, Tracked(failed), Tracked(pending), pushed, _, _) = head.exchange(
            source, node.as_ptr(), Ordering::Release, epoch, Tracked(&mut view), (Tracked(request), Ghost(None), Tracked(None)),
        );
        match result {
            Ok(_) => {
                access.close();
                return (Ok(()), pushed, Tracked(None), Ghost((publication, true)));
            }
            Err(now) => {
                proof { ThreadView::contains_trans(view@, prior, epoch@.value().publication_view); }
                let tracked (request, original) = pending.tracked_unwrap();
                let tracked observed = failed.tracked_unwrap();
                if let Some(reason) = sealed_by(now) {
                    // SAFETY: The failed CAS gave up neither ownership nor the saved link.
                    let (_restored, Tracked(after)) = unsafe { link.write_link(saved, Tracked(original), Tracked(view)) };
                    let Tracked(receipt) = head.observe_seal(epoch, Tracked(Some(request)), Tracked(&observed), Ghost(reason), Tracked(None));
                    proof {
                        assert(owns_link(_restored@));
                        assert(_restored@.0 == initial@.0);
                        assert(next_pointer(_restored@) == next_pointer(initial@));
                        ThreadView::contains_refl(after@);
                    }
                    access.close();
                    return (Err(reason), Tracked(None), Tracked(Some((receipt, _restored.get(), after))), Ghost((publication, true)));
                }
                _offer = Tracked(request);
                lease = Tracked(original);
                source = (now, Tracked(observed));
            }
        }
    }
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(super) fn seal<N: Linked>(head: &Head<N>, reason: Sealed, attempt: Tracked<SealAttempt>)
    -> ((taken, receipt, winner, epoch, seen): SealOutcome<N>)
    requires
        head.wf(),
        head.null() == ptr::null_mut::<N>(),
        attempt@.instance_id() == head.order_id(),

    ensures
        taken.valid(),
        receipt@.instance_id() == head.order_id(),
        receipt@.element().generation == epoch@.generation,
        receipt@.element().stamp > epoch@.first_write,
        winner@.is_some() == (receipt@.element().winner == attempt@.element()),
        head.sees(seen@@, receipt@.element().stamp),
        if winner@.is_some() {
            &&& winner@.unwrap().instance_id() == head.order_id()
            &&& winner@.unwrap().element() == receipt@.element().generation
            &&& receipt@.element().reason == reason
            &&& taken.order() == receipt@.element().pushed
            &&& taken.order().no_duplicates()
            &&& pointer_origins(taken.pointers(), receipt@.element().origins)
        } else {
            &&& taken.order().len() == 0
        },
{
    broadcast use group_thread_view_axioms;
    let (mut access, Tracked(mut view)) = raw::begin(head);
    let epoch = access.epoch();
    let ghost publication = epoch@.value();
    let mut _pending = attempt;
    let (mut source, _) = head.load(epoch, Tracked(&mut view), Tracked(None));
    loop
        invariant
            head.wf(),
            head.null() == ptr::null_mut::<N>(),
            access.valid(),
            access.wf(),
            epoch@.instance_id() == head.epoch_id(),
            publication == epoch@.value(),
            view@.contains(epoch@.value().publication_view),
            source.1@.instance_id() == head.versions_id(),
            source.1@.element() == super::epochs::version(source.1@.element().stamp, source.0),
            epoch@.value().first_write <= source.1@.element().stamp,
            source.0.addr() != 3,
            head.sees(view@, source.1@.element().stamp),
            _pending@ == attempt@,
            _pending@.instance_id() == head.order_id(),
    {
        if let Some(_closed) = sealed_by(source.0) {
            let receipt = head.observe_seal(epoch, Tracked(None), Tracked(source.1.borrow()), Ghost(_closed), Tracked(Some(_pending.get())));
            access.close();
            return (Taken::empty(Tracked(view)), receipt, Tracked(None), Ghost(publication), Tracked(view));
        }
        let ghost prior = view@;
        let (result, Tracked(failed), _, _, Tracked(closed), Tracked(retry)) = head.exchange(
            source, sentinel(reason), Ordering::AcqRel, epoch, Tracked(&mut view),
            (Tracked(None), Ghost(Some(reason)), Tracked(Some(_pending.get()))),
        );
        match result {
            Ok(previous) => {
                let tracked (receipt, winner, links) = closed.tracked_unwrap();
                access.close();
                let taken = Taken { state: TakenState { next: previous, links: TakenCustody(Tracked(Some(links))) } };
                return (taken, Tracked(receipt), Tracked(Some(winner)), Ghost(publication), Tracked(view));
            }
            Err(now) => {
                proof { ThreadView::contains_trans(view@, prior, epoch@.value().publication_view); }
                _pending = Tracked(retry.tracked_unwrap());
                let tracked observed = failed.tracked_unwrap();
                source = (now, Tracked(observed));
            }
        }
    }
}

#[allow(dead_code, reason = "checks composition of the actual stack operations")]
unsafe fn check_handoff<N: Linked>(
    head: &Head<N>, node: NonNull<N>, input: Tracked<LinkLease<N>>, seen: Tracked<ViewSeen>,
    fresh: Tracked<raw::FreshLink<N>>,
)
    requires
        head.wf(),
        fresh@.binding() == input@.0@,
        head.null() == ptr::null_mut::<N>(),
        node.as_ptr().addr() >= 4,
        owns_link(input@),
        input@.0@.node == node.as_ptr(),
        seen@@.contains(input@.1.thread_view()),
    opens_invariants any
{
    let ghost original_link = next_pointer(input@);
    let ghost binding = input@.0@;
    // SAFETY: The caller supplies the live node's exclusive link and its acquired view.
    let (_result, Tracked(pushed), Tracked(refusal), Ghost(push_info)) =
        unsafe { push(head, node, input, seen, fresh) };
    let ghost push_epoch = push_info.0;
    let attempt = head.begin_seal();
    let ghost id = attempt@.element();
    let (mut list, Tracked(closed), Tracked(mut winner), Ghost(seal_epoch), Tracked(seal_seen)) =
        seal(head, Sealed::Delivered, attempt);
    let ghost address = node.as_ptr().addr();
    let ghost order = list.order();
    let ghost pointers = list.pointers();
    proof {
        assert(winner.is_some() == (closed.element().winner == id));
        if _result.is_err() {
            let tracked (earlier, returned, ready) = refusal.tracked_unwrap();
            assert(owns_link(returned) && returned.0@ == binding && next_pointer(returned) == original_link);
            assert(ready@.contains(returned.1.thread_view()));
            if push_epoch.generation == seal_epoch.generation {
                head.same_seal(&earlier, &closed);
                assert(_result.unwrap_err() == closed.element().reason);
            }
        } else if push_epoch.generation == seal_epoch.generation {
            let tracked entry = pushed.tracked_unwrap();
            head.admission_in_seal(&entry, &closed);
            assert(closed.element().pushed.contains(address));
            if winner.is_some() {
                assert(order.contains(address) && order.no_duplicates());
                super::handoff::winning_chain_contains(head, &entry, &closed, pointers, node.as_ptr());
                assert(pointers[address] == node.as_ptr());
            }
        }
    }
    let (_next, Tracked(returned)) = list.next_owned();
    proof {
        if _result.is_ok() && winner.is_some() && push_epoch.generation == seal_epoch.generation
            && order.len() > 0 && order.last() == address
        {
            assert(_next.unwrap().as_ptr() == node.as_ptr());
            assert(owns_link(returned.unwrap().0));
        }
    }
    let (_observed, _read, Tracked(observed_seal), Ghost(read_info)) =
        sealed(head, Tracked(Some((seal_seen, closed.clone()))));
    let (_list, Tracked(later), Tracked(next_winner), Ghost(later_epoch), _) =
        seal::<N>(head, Sealed::Abandoned, head.begin_seal());
    let ghost read_epoch = read_info.0;
    proof {
        if read_epoch.generation == seal_epoch.generation {
            assert(_observed == Some(closed.element().reason));
            head.same_seal(&closed, observed_seal.tracked_borrow());
            assert(_read@.element().stamp == closed.element().stamp);
        }
        if seal_epoch.generation == later_epoch.generation {
            head.same_seal(&closed, &later);
            if winner.is_some() && next_winner.is_some() {
                winner.tracked_borrow_mut().unique(next_winner.tracked_borrow());
                assert(false);
            }
        }
    }
}

} // verus!

// The chain leases are erased proof state; `Taken<N>` inherits its auto traits solely from `next: *mut N`.
impl<N> Unpin for TakenCustody<N> {}
impl<N> core::panic::UnwindSafe for TakenCustody<N> {}
impl<N> core::panic::RefUnwindSafe for TakenCustody<N> {}
