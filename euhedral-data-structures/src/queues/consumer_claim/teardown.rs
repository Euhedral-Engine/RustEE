// verus: proven
//! Withdrawal of a free flag's roles by the exclusive destructor.

use super::QueueClaim;
use crate::queues::WriterState;
use crate::queues::consumer_reader::{ParkedReader, ReaderEnrollment};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
use vstd::prelude::*;
use vstd::resource::Loc;

#[cfg(verus_keep_ghost)]
use super::claim_namespace;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::parked_reader_matches;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::group_thread_view_axioms;

verus! {

broadcast use group_thread_view_axioms;

/// What a flag held at its last write once the flag was taken apart: the parked roles, whether a handle
/// still held the flag, and the view of the write that last released it.
#[allow(dead_code, reason = "the withdrawn roles are erased")]
pub(in crate::queues) tracked struct FreeRoles {
    tracked writer: Option<ViewAt<WriterState>>,
    tracked reader: Option<ParkedReader>,
    ghost locked: bool,
    ghost latest: ThreadView,
    ghost startup: Option<ThreadView>,
    ghost parking: Option<Loc>,
}

impl FreeRoles {
    #[verifier::type_invariant]
    closed spec fn covered(&self) -> bool {
        &&& self.writer matches Some(w) ==> self.reaches(w.thread_view())
        &&& self.reader matches Some(r) ==> self.reaches(match r.1.1 {
            Some(receipt) => receipt.thread_view(),
            None => r.1.0@.seen,
        })
    }

    closed spec fn reaches(&self, seen: ThreadView) -> bool {
        self.latest.contains(seen) || (self.startup matches Some(s) && s.contains(seen))
    }

    /// A handle still held the flag when it was last written.
    pub(in crate::queues) closed spec fn locked(&self) -> bool { self.locked }

    pub(in crate::queues) closed spec fn writer(&self) -> Option<ViewAt<WriterState>> { self.writer }

    pub(in crate::queues) closed spec fn reader(&self) -> Option<ParkedReader> { self.reader }

    pub(in crate::queues) closed spec fn parking(&self) -> Option<Loc> { self.parking }

    pub(in crate::queues) closed spec fn startup(&self) -> Option<ThreadView> { self.startup }

    /// `view` includes the flag's last write and the construction-time view its roles were parked under.
    pub(in crate::queues) closed spec fn visible_in(&self, view: ThreadView) -> bool {
        &&& view.contains(self.latest)
        &&& self.startup matches Some(s) ==> view.contains(s)
    }

    pub(in crate::queues) proof fn writer_visible(tracked &self, view: ThreadView)
        requires self.visible_in(view), self.writer().is_some(),
        ensures view.contains(self.writer().unwrap().thread_view()),
    {
        use_type_invariant(self);
    }

    pub(in crate::queues) proof fn reader_visible(tracked &self, view: ThreadView)
        requires self.visible_in(view), self.reader() matches Some(r) && r.1.1.is_none(),
        ensures view.contains(self.reader().unwrap().1.0@.seen),
    {
        use_type_invariant(self);
    }

    pub(in crate::queues) proof fn into_roles(tracked self)
        -> (tracked roles: (Option<ViewAt<WriterState>>, Option<ParkedReader>))
        ensures roles.0 == self.writer(), roles.1 == self.reader(),
    {
        (self.writer, self.reader)
    }
}

impl QueueClaim {
    /// Takes the flag apart at exclusive cleanup and returns what it held.
    ///
    /// The returned roles are present exactly when the flag was free, the role belongs to this queue and
    /// the flag's enrollment is the caller's. A flag that a handle still held when last written yields
    /// no role and says so in `locked`.
    #[inline(always)]
    #[allow(dead_code, reason = "the bounded destructor composes this at the Core")]
    pub(in crate::queues) fn withdraw_free_roles(
        &mut self, Tracked(enrollment): Tracked<Option<&ReaderEnrollment>>,
    ) -> (roles: Tracked<FreeRoles>)
        requires
            old(self).ready(),
            enrollment matches Some(e) ==> e.id() == old(self).enrollment_id() && e@.is_some(),
        ensures
            !final(self).ready(),
            final(self).loc() == old(self).loc(), final(self).id() == old(self).id(),
            final(self).reader_head() == old(self).reader_head(),
            final(self).writer_head() == old(self).writer_head(),
            final(self).enrollment_id() == old(self).enrollment_id(),
            roles@.startup() == old(self).initial_reader_view(),
            !old(self).writer_role() || roles@.locked() ==> roles@.writer().is_none(),
            !old(self).reader_role() || roles@.locked() ==> roles@.reader().is_none(),
            enrollment is Some && !roles@.locked() ==> {
                &&& old(self).writer_role() ==> roles@.writer().is_some()
                &&& old(self).reader_role() ==> roles@.reader().is_some()
            },
            roles@.writer() matches Some(w) ==> {
                &&& w.value().valid()
                &&& old(self).writer_head() == Some(w.value().head())
                &&& enrollment matches Some(e) ==> e@ == Some(w.value().writer().id())
            },
            roles@.reader() matches Some(r) ==> {
                &&& old(self).reader_head() == Some(r.0.0@)
                &&& parked_reader_matches(r, old(self).id(), roles@.parking())
                &&& enrollment matches Some(e) ==> e@ == Some(r.1.0.id()) && e.parking_id() == roles@.parking()
            },
        opens_invariants [claim_namespace()]
        no_unwind
    {
        proof { use_type_invariant(&*self); }
        let tracked roles;
        proof {
            let ghost key = self.key@;
            let tracked shared = self.invariant.borrow_mut().tracked_take();
            let tracked state = shared.into_inner();
            let tracked (points, ((authority, available), (reader, ((enrolled, pending), writer)))) = state;
            let ghost (latest, locked, view, enrolled_id, parking_id) = authority@;
            if enrollment.is_some() {
                let tracked witness = enrollment.tracked_unwrap();
                witness.binding();
                enrolled.agree(&witness.token);
            }
            let ghost startup = if key.4.is_some() { Some(key.4.unwrap().1) } else { None };
            roles = FreeRoles { writer, reader, locked, latest: view, startup, parking: parking_id };
        }
        Tracked(roles)
    }
}

} // verus!
