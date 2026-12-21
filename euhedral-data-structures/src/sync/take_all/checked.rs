// verus: proven
//! Publishes links, takes a generation and advances its owned intrusive list.

use super::head::Head;
use super::types::{Admission, TakenLinks};
use super::{Linked, Sealed, raw, sealed_by, sentinel};
use core::ptr::{self, NonNull};
use core::sync::atomic::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::links::{chain_matches, entry_matches, next_pointer, owns_link, remove_last_link};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};

verus! {

type PushOutcome<N> = (Result<(), Sealed>, Tracked<Option<Admission>>, Ghost<Option<(*mut N, *mut N)>>);

#[verifier::reject_recursive_types(N)]
#[must_use = "the nodes taken are lost if the list is not iterated"]
pub struct Taken<N: Linked> {
    next: *mut N,
    #[allow(dead_code, reason = "only the proof reads the chain leases")]
    links: Tracked<Option<TakenLinks<N>>>,
}

impl<N: Linked> Taken<N> {
    pub closed spec fn valid(&self) -> bool {
        let (order, pointers) = self.links@.unwrap().0@;
        &&& self.links@.is_some()
        &&& order.no_duplicates()
        &&& chain_matches(self.links@.unwrap().1, order, pointers, ptr::null_mut(), self.links@.unwrap().2@)
        &&& if order.len() == 0 {
            self.next == ptr::null_mut()
        } else {
            &&& self.next == pointers[order.last()]
            &&& self.next.addr() == order.last()
            &&& self.next.addr() >= 4
        }
    }

    pub closed spec fn order(&self) -> Seq<usize> {
        self.links@.unwrap().0@.0
    }

    #[inline]
    fn empty(Tracked(view): Tracked<euhedral_weak_memory::thread_view::ViewSeen>) -> (list: Self)
        ensures list.valid(), list.order().len() == 0,
    {
        let tracked links = (Ghost((Seq::empty(), Map::empty())), Map::tracked_empty(), view);
        Self { next: ptr::null_mut(), links: Tracked(Some(links)) }
    }

    #[inline]
    pub(super) fn next_owned(&mut self) -> (node: Option<NonNull<N>>)
        requires old(self).valid(),
        ensures
            final(self).valid(),
            if old(self).order().len() > 0 {
                &&& node.is_some()
                &&& node.unwrap().as_ptr().addr() == old(self).order().last()
                &&& final(self).order() == old(self).order().drop_last()
            } else {
                &&& node.is_none()
                &&& final(self).order() == old(self).order()
            },
    {
        broadcast use vstd::seq_lib::group_seq_properties;
        let node = NonNull::new(self.next)?;
        let ghost (order, pointers) = self.links@.unwrap().0@;
        let ghost address = order.last();
        proof {
            assert(order.len() > 0);
            let (facts, chain, ready) = self.links@.unwrap();
            assert(entry_matches(chain, facts@.0, order.len() - 1, pointers, ptr::null_mut(), ready@));
            assert(chain.dom().contains(address));
        }
        // SAFETY: The winning seal gave this caller the list and the node stays valid until yielded.
        let link = unsafe {
            raw::borrow_link(node, Tracked(self.links.borrow().tracked_borrow().1.tracked_borrow(address)))
        };
        let tracked (facts, mut leases, view) = self.links.borrow_mut().tracked_take();
        let tracked permission = leases.tracked_remove(address);
        // SAFETY: The head's seal acquired the link publication and this call holds the lease.
        let (next, _, Tracked(after)) = unsafe { link.read_link(Tracked(permission), Tracked(view)) };
        proof {
            remove_last_link(old(self).links@.unwrap().1, order, pointers, ptr::null_mut(), view@);
            super::links::chain_visible_at(leases, order.drop_last(), pointers, ptr::null_mut(), view@, after@);
            let kept = order.drop_last();
            if kept.len() > 0 {
                assert(entry_matches(leases, kept, kept.len() - 1, pointers, ptr::null_mut(), after@));
                assert(next == pointers[kept.last()]);
            }
        }
        self.next = next;
        self.links = Tracked(Some((Ghost((order.drop_last(), pointers)), leases, after)));
        Some(node)
    }
}

#[inline]
pub(super) fn sealed<N>(head: &Head<N>) -> (reason: Option<Sealed>)
    requires head.wf(),
{
    let (mut access, Tracked(mut view)) = raw::begin(head);
    let (current, _) = head.load(access.epoch(), Tracked(&mut view));
    access.close();
    sealed_by(current)
}

#[inline]
pub(super) unsafe fn reopen<N>(head: &Head<N>)
    requires head.wf(), head.null() == ptr::null_mut::<N>(),
{
    // SAFETY: The caller orders all access to the old stack before reopening its empty head.
    let (reset, Tracked(mut view)) = unsafe { raw::ready_to_reopen(head) };
    head.reopen(ptr::null_mut(), reset, Tracked(&mut view));
}

#[inline]
#[verifier::exec_allows_no_decreases_clause]
pub(super) unsafe fn push<N: Linked>(head: &Head<N>, node: NonNull<N>)
    -> ((result, pushed, refusal): PushOutcome<N>)
    requires
        head.wf(),
        node.as_ptr().addr() >= 4,
    ensures
        result.is_ok() == pushed@.is_some(),
        pushed@.is_some() ==> {
            &&& pushed@.unwrap().instance_id() == head.order_id()
            &&& pushed@.unwrap().element().1 == node.as_ptr().addr()
        },
        refusal@.is_some() ==> result.is_err() && refusal@.unwrap().0 == refusal@.unwrap().1,
{
    broadcast use group_thread_view_axioms;
    let (mut access, Tracked(mut view)) = raw::begin(head);
    let mut source = head.load(access.epoch(), Tracked(&mut view));
    if let Some(reason) = sealed_by(source.0) {
        access.close();
        return (Err(reason), Tracked(None), Ghost(None));
    }
    // SAFETY: The caller keeps the node valid and grants exclusive link access until handback.
    let (link, lease) = unsafe { raw::new_link_lease(node, Tracked(view)) };
    // SAFETY: The newly acquired lease is private to this push.
    let (saved, mut lease, Tracked(saved_view)) = unsafe { link.read_link(lease, Tracked(view)) };
    let epoch = access.epoch();
    proof {
        ThreadView::contains_trans(saved_view@, view@, epoch@.value().publication_view);
        view = saved_view;
    }
    // SAFETY: The push caller's unique link cannot be reserved by another submission.
    let mut _offer = unsafe { raw::reserve(head, epoch, Tracked(lease.borrow())) };
    loop
        invariant
            head.wf(),
            access.valid(),
            access.wf(),
            epoch@.instance_id() == head.epoch_id(),
            view@.contains(epoch@.value().publication_view),
            source.1@.instance_id() == head.versions_id(),
            source.1@.element() == super::epochs::version(source.1@.element().stamp, source.0),
            epoch@.value().first_write <= source.1@.element().stamp,
            source.0.addr() == 0 || source.0.addr() >= 4,
            owns_link(lease@),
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
        let (result, Tracked(failed), Tracked(pending), pushed, _) = head.exchange(
            source, node.as_ptr(), Ordering::Release, epoch, Tracked(&mut view), (Tracked(request), Ghost(None)),
        );
        match result {
            Ok(_) => {
                access.close();
                return (Ok(()), pushed, Ghost(None));
            }
            Err(now) => {
                proof { ThreadView::contains_trans(view@, prior, epoch@.value().publication_view); }
                let tracked (request, original) = pending.tracked_unwrap();
                let tracked observed = failed.tracked_unwrap();
                if let Some(reason) = sealed_by(now) {
                    // SAFETY: The failed CAS gave up neither ownership nor the saved link.
                    let (_restored, _) = unsafe { link.write_link(saved, Tracked(original), Tracked(view)) };
                    head.refuse(epoch, Tracked(request), Tracked(observed), Ghost(reason));
                    access.close();
                    return (Err(reason), Tracked(None), Ghost(Some((saved, next_pointer(_restored@)))));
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
pub(super) fn seal<N: Linked>(head: &Head<N>, reason: Sealed) -> (taken: Taken<N>)
    requires head.wf(), head.null() == ptr::null_mut::<N>(),
    ensures taken.valid(),
{
    broadcast use group_thread_view_axioms;
    let (mut access, Tracked(mut view)) = raw::begin(head);
    let epoch = access.epoch();
    let mut source = head.load(epoch, Tracked(&mut view));
    loop
        invariant
            head.wf(),
            head.null() == ptr::null_mut::<N>(),
            access.valid(),
            access.wf(),
            epoch@.instance_id() == head.epoch_id(),
            view@.contains(epoch@.value().publication_view),
            source.1@.instance_id() == head.versions_id(),
            source.1@.element() == super::epochs::version(source.1@.element().stamp, source.0),
            epoch@.value().first_write <= source.1@.element().stamp,
            source.0.addr() != 3,
    {
        if sealed_by(source.0).is_some() {
            access.close();
            return Taken::empty(Tracked(view));
        }
        let ghost prior = view@;
        let (result, Tracked(failed), _, _, Tracked(closed)) = head.exchange(
            source, sentinel(reason), Ordering::AcqRel, epoch, Tracked(&mut view),
            (Tracked(None), Ghost(Some(reason))),
        );
        match result {
            Ok(previous) => {
                let tracked (_, links) = closed.tracked_unwrap();
                access.close();
                return Taken { next: previous, links: Tracked(Some(links)) };
            }
            Err(now) => {
                proof { ThreadView::contains_trans(view@, prior, epoch@.value().publication_view); }
                let tracked observed = failed.tracked_unwrap();
                source = (now, Tracked(observed));
            }
        }
    }
}

} // verus!
