// verus: proven
//! A bounded poll from the selected slot through its original head Release.

use super::{CompactPointer, PointerSlot, native};
use crate::queues::chunk::boxed_storage::CompactReadParts;
use crate::queues::core::Core;
use crate::queues::sp_access::QueueWord;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{CompactBoundedState, CompactPublication};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontRead;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::StoreData;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T: CompactPointer> PointerSlot<T> {
    /// Polls the exact bounded slot selected by the caller's head observation.
    ///
    /// # Safety
    ///
    /// The caller must hold this Core's sole consumer role and a live reference
    /// to its original bounded slot at the supplied head. Every previous peek
    /// borrow must have ended.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "checked callers supply the exact same-Core slot loan"
    )]
    #[verus_spec(result =>
        with Tracked(protocol): Tracked<&CompactBoundedState<T>>, Tracked(role): Tracked<&RoleRight>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<HeadCursor>, Ghost(sample): Ghost<HeadSample>
            -> events: Ghost<(FrontRead<*mut u8>, Option<(T, StoreData, StoreData, ThreadView)>)>
        requires
            protocol.matches_core(core), role.matches(&core.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            old(view)@.contains(sample.after), old(reader).id() == protocol.reader_id(),
            old(reader)@.at_published_head(), !old(reader)@.parked,
            sample.at(core.head_counter().loc(), old(reader)@.published, sample.before, sample.after),
            head == sample.word, cursor.at(head), cursor.position().first == 2 * old(reader)@.published,
            cursor.position().word == core.head_counter().loc(),
            cursor.position().published_stamp == sample.read.timestamp,
            cursor.position().completed == 0, cursor.position().limit == 1, !cursor.position().pending,
            ({
                let key = protocol.window_key();
                let index = old(reader)@.ticket % key.cells.len() as int;
                &&& 0 <= index < protocol.slot_values().len()
                &&& *self == protocol.slot_values()[index]
            }),
        ensures
            final(reader).id() == old(reader).id(), final(view)@.contains(old(view)@),
            events@.0.at(self.ptr.loc(), old(reader)@.ticket,
                (old(reader)@.ticket % protocol.window_key().cells.len() as int) as usize,
                core::ptr::null_mut::<u8>(), old(view)@, events@.0.after),
            result.is_none() == events@.0.publication.is_none(),
            result.is_none() ==> final(reader)@ == old(reader)@ && events@.1.is_none(),
            result.is_some() ==> {
                &&& events@.1.is_some()
                &&& result.unwrap() == events@.1.unwrap().0
                &&& events@.0.read.timestamp < events@.1.unwrap().1.timestamp
                &&& events@.1.unwrap().1.order == core::sync::atomic::Ordering::Relaxed
                &&& events@.1.unwrap().2.order == core::sync::atomic::Ordering::Release
                &&& events@.1.unwrap().2.message_view.contains(events@.1.unwrap().3)
                &&& final(reader)@ == (ReaderProgress {
                    ticket: old(reader)@.ticket + 1, published: old(reader)@.published + 1,
                    seen: final(view)@, ..old(reader)@
                })
            },
        opens_invariants any
        no_unwind
    )]
    pub(in crate::queues::chunk) unsafe fn poll_bounded_payload(
        &self,
        core: &Core<T, Self>,
        head: i64,
    ) -> Option<T> {
        proof_decl! {
            let tracked shared = protocol.borrow_slots(core);
            let ghost index = shared.constant().index(reader@.ticket);
            assert(self.bounded_word() == shared.constant().window.cells[index as int]);
            self.bounded_word_is_tag();
            let tracked owned;
            let ghost acquire;
        }
        let observed = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Tracked(owned), Ghost(acquire)) }
            self.ptr.claim_bounded::<CompactReadParts<T>, ()>()
        };
        proof_decl! { let ghost receipts; }
        let result = if observed.addr() == 0 {
            proof! { receipts = (acquire, None); }
            None
        } else {
            proof_decl! {
                assert(owned.is_some());
                let tracked packed = owned.tracked_unwrap();
                let tracked published = CompactPublication::unpack_recorded(
                    protocol.slot_values(), index, packed, acquire.point, acquire.publication.unwrap());
                let tracked readable = published.access(self, acquire.point, *view);
                let ghost expected = readable.item();
            }
            proof_decl! { let ghost reload_point; let ghost reload; }
            let raw = {
                proof_with! { Tracked(shared), Tracked(&*reader), Tracked(view), Ghost(acquire) => (Ghost(reload_point), Ghost(reload)) }
                self.ptr.reload_claimed::<CompactReadParts<T>, ()>()
            };
            proof_decl! {
                assert(reload_point.loc() == acquire.point.loc());
                assert(reload.timestamp == acquire.read.timestamp);
                let ghost clear;
            }
            // SAFETY: The exclusive front owner now holds the original pointer loaded from this cell.
            unsafe {
                proof_with! { Tracked(shared), Tracked(reader), Tracked(view), Ghost(acquire) => Ghost(clear) }
                self.ptr.clear_claimed::<CompactReadParts<T>>();
            }
            // SAFETY: The matching lease is consumed after clearing the original pointer word.
            let item = verus_exec_expr! { unsafe { native::recover(raw, Tracked(readable.lease), Tracked(&*view)) } };
            proof_decl! { let tracked mut cursor = cursor; let ghost cleared_seen = view@; }
            let next = {
                proof_with! { Tracked(&mut cursor) }
                QueueWord::sc_advance::<false>(head)
            };
            proof_decl! { let ghost commit; }
            // SAFETY: This same reader emptied the original front before advancing the head.
            unsafe {
                proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => Ghost(commit) }
                core.head_word()
                    .sc_commit_bounded_head::<CompactReadParts<T>, (), *mut u8>(next);
            }
            proof! { receipts = (acquire, Some((expected, clear.2, commit.2, cleared_seen))); }
            Some(item)
        };
        proof_with! { |= Ghost(receipts) }
        result
    }
}
