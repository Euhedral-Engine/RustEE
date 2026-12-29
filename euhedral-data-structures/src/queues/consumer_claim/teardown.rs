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
use crate::queues::chunk::compact_payload::ParkingReceipt;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::parked_reader_matches;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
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
    ghost flag: Loc,
    ghost enrolled: bool,
    ghost writer_role: bool,
    ghost reader_role: bool,
}

impl FreeRoles {
    #[verifier::type_invariant]
    closed spec fn covered(&self) -> bool {
        &&& self.enrolled && !self.locked && self.writer_role ==> self.writer.is_some()
        &&& self.enrolled && !self.locked && self.reader_role ==> self.reader.is_some()
        &&& self.writer matches Some(w) ==> {
            &&& self.reaches(w.thread_view())
            &&& w.value().valid()
            &&& w.thread_view().contains(w.value().required_view())
        }
        &&& self.reader matches Some(r) ==> {
            &&& parked_reader_matches(r, self.flag, self.parking)
            &&& r.1.1 matches Some(receipt) ==> Some(receipt.value().id()) == self.parking
            &&& self.reaches(match r.1.1 {
                Some(receipt) => receipt.thread_view(),
                None => r.1.0@.seen,
            })
        }
    }

    closed spec fn reaches(&self, seen: ThreadView) -> bool {
        self.latest.contains(seen) || (self.startup matches Some(s) && s.contains(seen))
    }

    /// A handle still held the flag when it was last written.
    pub(in crate::queues) closed spec fn locked(&self) -> bool { self.locked }

    /// The flag was enrolled and parks a writer when it is free.
    pub(in crate::queues) closed spec fn holds_writer_role(&self) -> bool { self.enrolled && self.writer_role }

    /// The flag was enrolled and parks a reader when it is free.
    pub(in crate::queues) closed spec fn holds_reader_role(&self) -> bool { self.enrolled && self.reader_role }

    pub(in crate::queues) closed spec fn writer(&self) -> Option<ViewAt<WriterState>> { self.writer }

    pub(in crate::queues) closed spec fn reader(&self) -> Option<ParkedReader> { self.reader }

    pub(in crate::queues) closed spec fn parking(&self) -> Option<Loc> { self.parking }

    pub(in crate::queues) closed spec fn startup(&self) -> Option<ThreadView> { self.startup }

    /// The id of the writer the flag holds.
    pub(in crate::queues) closed spec fn writer_id(&self) -> Loc { self.writer.unwrap().value().writer().id() }

    /// The id of the reader the flag holds.
    pub(in crate::queues) closed spec fn reader_id(&self) -> Loc { self.reader.unwrap().1.0.id() }

    /// The flag holds an idle writer.
    pub(in crate::queues) closed spec fn has_writer(&self) -> bool { self.writer.is_some() }

    /// The flag holds an unparked, unclaimed reader that no parking receipt stands for.
    pub(in crate::queues) closed spec fn has_idle_reader(&self) -> bool {
        self.reader matches Some(r) && r.1.1.is_none()
    }

    /// The reader the flag holds, if any, has no parking receipt standing for it.
    pub(in crate::queues) closed spec fn reader_unparked(&self) -> bool {
        self.reader matches Some(r) ==> r.1.1.is_none()
    }

    pub(in crate::queues) proof fn without_receipt(tracked &self)
        requires self.parking().is_none(),
        ensures self.reader_unparked(),
    {
        use_type_invariant(self);
    }

    /// The reader the flag holds, if any, has no unified SPSC front parked outside the flag.
    pub(in crate::queues) closed spec fn reader_front_unparked(&self) -> bool {
        self.reader matches Some(r) ==> !r.1.0@.front_parked
    }

    /// The end of the idle writer's window.
    pub(in crate::queues) closed spec fn writer_end(&self) -> int { self.writer.unwrap().value().writer()@.end as int }

    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    /// The first ticket still in the queue includes a front the reader has claimed but not taken.
    pub(in crate::queues) closed spec fn first(&self) -> int { self.reader.unwrap().1.0@.published }

    /// `view` includes the flag's last write and the construction-time view its roles were parked under.
    pub(in crate::queues) closed spec fn visible_in(&self, view: ThreadView) -> bool {
        &&& view.contains(self.latest)
        &&& self.startup matches Some(s) ==> view.contains(s)
    }

    /// Keep the parked producer cursor until final withdrawal authenticates its share.
    pub(in crate::queues) proof fn into_writer_state(tracked self, tracked view: ViewSeen) -> (tracked out: WriterState)
        requires self.visible_in(view@), !self.locked(), self.holds_writer_role(),
        ensures
            self.has_writer(),
            out == self.writer().unwrap().value(), out.valid(),
            out.writer().id() == self.writer_id(), out.writer()@.end == self.writer_end(),
            view@.contains(out.required_view()), view@.contains(out.writer()@.seen),
            out.cursor_park() matches Some(t) ==> t@ matches Some((pv, _)) && view@.contains(pv),
    {
        use_type_invariant(&self);
        let tracked w = self.writer.tracked_unwrap();
        let ghost seen = w.value().writer()@.seen;
        if self.latest.contains(w.thread_view()) {
            ThreadView::contains_trans(view@, self.latest, w.thread_view());
        } else {
            ThreadView::contains_trans(view@, self.startup.unwrap(), w.thread_view());
        }
        ThreadView::contains_trans(view@, w.thread_view(), w.value().required_view());
        if w.value().cursor_park().is_some() {
            ThreadView::contains_trans(w.value().required_view(), seen.join(w.value().startup()), seen);
        }
        ThreadView::contains_trans(view@, w.value().required_view(), seen);
        if let Some(t) = w.value().cursor_park() {
            ThreadView::contains_trans(view@, w.value().required_view(), t@.unwrap().0);
        }
        w.into_inner(view)
    }

    /// The idle writer, for a destructor whose view includes the flag's last write.
    pub(in crate::queues) proof fn into_writer(tracked self, tracked view: ViewSeen) -> (tracked out: PhysicalWriter)
        requires self.visible_in(view@), !self.locked(), self.holds_writer_role(),
        ensures
            self.has_writer(),
            out.id() == self.writer_id(), !out@.reserved, view@.contains(out@.seen), out@.end == self.writer_end(),
    {
        self.into_writer_state(view).into_parts().0
    }

    /// Recover the reader and, for a claimed front, the receipt for its parked readable.
    pub(in crate::queues) proof fn into_reader_and_receipt(tracked self, tracked view: ViewSeen)
        -> (tracked out: (PhysicalReader, Option<ParkingReceipt>))
        requires self.visible_in(view@), !self.locked(), self.holds_reader_role(),
        ensures
            out.0.id() == self.reader_id(), !out.0@.parked, !out.0@.loaned(), !out.0@.taken,
            !out.0@.front_parked == self.reader_front_unparked(),
            view@.contains(out.0@.seen), out.0@.published == self.first(),
            out.1.is_none() == self.reader_unparked(),
            out.1.is_none() ==> out.0@.at_published_head(),
            out.1 matches Some(receipt) ==> {
                &&& Some(receipt.id()) == self.parking()
                &&& receipt.matches_reader(out.0, self.flag())
            },
    {
        use_type_invariant(&self);
        let tracked (_head, (reader, receipt)) = self.reader.tracked_unwrap();
        let ghost seen = if receipt.is_some() { receipt.unwrap().thread_view() } else { reader@.seen };
        if self.latest.contains(seen) {
            ThreadView::contains_trans(view@, self.latest, seen);
        } else {
            ThreadView::contains_trans(view@, self.startup.unwrap(), seen);
        }
        if receipt.is_some() {
            ThreadView::contains_trans(view@, seen, reader@.seen);
            (reader, Some(receipt.tracked_unwrap().into_inner(view)))
        } else {
            (reader, None)
        }
    }

    /// The idle reader, for a destructor whose view includes the flag's last write.
    pub(in crate::queues) proof fn into_reader(tracked self, tracked view: ViewSeen) -> (tracked out: PhysicalReader)
        requires self.visible_in(view@), !self.locked(), self.holds_reader_role(), self.reader_unparked(),
        ensures
            self.has_idle_reader(),
            out.id() == self.reader_id(), !out@.claimed(), !out@.parked, !out@.taken, out@.at_published_head(),
            !out@.front_parked == self.reader_front_unparked(),
            view@.contains(out@.seen), out@.ticket == self.first(),
    {
        use_type_invariant(&self);
        self.into_reader_and_receipt(view).0
    }
}

/// What `withdraw_free_roles` leaves: the flag taken apart, its identity kept and the roles it parked.
pub(in crate::queues) open spec fn withdrawn(
    before: QueueClaim, after: QueueClaim, enrollment: Option<&ReaderEnrollment>, roles: FreeRoles,
) -> bool {
    &&& !after.ready()
    &&& after.loc() == before.loc()
    &&& after.id() == before.id()
    &&& after.reader_head() == before.reader_head()
    &&& after.writer_head() == before.writer_head()
    &&& after.enrollment_id() == before.enrollment_id()
    &&& roles.startup() == before.initial_reader_view()
    &&& roles.flag() == before.id()
    &&& roles.holds_writer_role() == (enrollment is Some && before.writer_role())
    &&& roles.holds_reader_role() == (enrollment is Some && before.reader_role())
    &&& (!before.writer_role() || roles.locked()) ==> roles.writer().is_none()
    &&& (!before.reader_role() || roles.locked()) ==> roles.reader().is_none()
    &&& (enrollment is Some && !roles.locked()) ==> {
        &&& before.writer_role() ==> roles.writer().is_some()
        &&& before.reader_role() ==> roles.reader().is_some()
    }
    &&& roles.writer() matches Some(w) ==> {
        &&& w.value().valid()
        &&& roles.writer_id() == w.value().writer().id()
        &&& before.writer_head() == Some(w.value().head())
        &&& enrollment matches Some(e) ==> e@ == Some(w.value().writer().id())
    }
    &&& roles.reader() matches Some(r) ==> {
        &&& before.reader_head() == Some(r.0.0@)
        &&& roles.reader_id() == r.1.0.id()
        &&& parked_reader_matches(r, before.id(), roles.parking())
        &&& enrollment matches Some(e) ==> e@ == Some(r.1.0.id()) && e.parking_id() == roles.parking()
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
            withdrawn(*old(self), *final(self), enrollment, roles@),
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
            let ghost (latest, locked, view, enrolled_id, parking_id, _) = authority@;
            if enrollment.is_some() {
                let tracked witness = enrollment.tracked_unwrap();
                witness.binding();
                enrolled.agree(&witness.token);
            }
            let ghost startup = if key.4.is_some() { Some(key.4.unwrap().1) } else { None };
            roles = FreeRoles { writer, reader, locked, latest: view, startup, parking: parking_id, flag: key.1,
                enrolled: enrollment.is_some(), writer_role: self.writer_role(), reader_role: self.reader_role() };
        }
        Tracked(roles)
    }
}

} // verus!
