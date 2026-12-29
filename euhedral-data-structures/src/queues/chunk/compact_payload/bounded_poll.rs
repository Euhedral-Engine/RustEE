// verus: proven
//! A bounded poll from the selected slot through its original head Release.

use super::{CompactPointer, PointerSlot, native};
use crate::queues::chunk::boxed_storage::CompactReadParts;
use crate::queues::core::Core;
use crate::queues::sp_access::QueueWord;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{CompactBoundedState, CompactPublication, HeldCompactFront};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::LINK_ADDRESS;
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::{
    CompactReload, HeadRelease, PollHit, PollReceipt, SlotClear,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;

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
    /// borrow must have ended. A reader that keeps a held front passes it with
    /// the credit that gives its word back: the poll repeats the front's Acquire,
    /// restores the word, and consumes exactly that front.
    #[inline(always)]
    #[allow(
        dead_code,
        reason = "checked callers supply the exact same-Core slot loan"
    )]
    #[verus_spec(result =>
        with Tracked(protocol): Tracked<&CompactBoundedState<T>>, Tracked(role): Tracked<&RoleRight>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<HeadCursor>, Ghost(sample): Ghost<HeadSample>,
            Tracked(held): Tracked<Option<HeldCompactFront<T>>>,
            Tracked(credit): Tracked<Option<OpenInvariantCredit>>
            -> evidence: (Ghost<PollReceipt<CompactReadParts<T>, *mut u8, CompactReload>>,
                Tracked<Option<ClaimedPublication<CompactReadParts<T>, *mut u8>>>)
        requires
            protocol.matches_core(core), role.matches(&core.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            old(view)@.contains(sample.after), old(reader).id() == protocol.reader_id(),
            !old(reader)@.parked, held.is_some() == credit.is_some(),
            if let Some(front) = held {
                &&& front.matches(self, *old(reader)) &&& front.repeats(protocol, *old(reader))
                &&& front.visible(old(view)@) &&& front.registry() == protocol.registry_id()
            } else {
                old(reader)@.at_published_head() && !old(reader)@.republished && !old(reader)@.front_parked
            },
            sample.at(core.head_counter().loc(), old(reader)@.published, sample.before, sample.after),
            head == sample.word, cursor.at(head), cursor.position().first == 2 * old(reader)@.published,
            cursor.position().word == core.head_counter().loc(),
            cursor.position().published_stamp == sample.read.timestamp,
            cursor.position().completed == 0, cursor.position().limit == 1, !cursor.position().pending,
            ({
                let key = protocol.window_key();
                let index = old(reader)@.published % key.cells.len() as int;
                &&& 0 <= index < protocol.slot_values().len()
                &&& *self == protocol.slot_values()[index]
            }),
        ensures
            final(reader).id() == old(reader).id(), final(view)@.contains(old(view)@),
            evidence.0@.front.at(self.ptr.loc(), old(reader)@.published,
                (old(reader)@.published % protocol.window_key().cells.len() as int) as usize,
                core::ptr::null_mut::<u8>(), old(view)@, evidence.0@.front.after),
            evidence.0@.front.follows_vacancy_floor(old(reader)@.seen),
            result.is_none() == evidence.0@.front.publication.is_none(),
            result.is_none() == evidence.0@.consumed.is_none(),
            result.is_none() == evidence.1@.is_none(),
            held matches Some(front) ==> result.is_some() && result.unwrap() == front.item(),
            evidence.1@ matches Some(claim) ==> {
                &&& Some(claim.registry()) == protocol.shared_key().registry
                &&& claim.record().ticket == evidence.0@.front.ticket
                &&& claim.record().cell == evidence.0@.front.point.loc()
                &&& claim.record().message == evidence.0@.front.publication.unwrap()
                &&& claim.record().payload == evidence.0@.consumed.unwrap().publication
            },
            result.is_none() ==> final(reader)@ == old(reader)@ && evidence.0@.front.after == final(view)@,
            result.is_some() ==> {
                let hit = evidence.0@.consumed.unwrap();
                &&& evidence.0@.front.word.addr() != 0 && evidence.0@.front.word.addr() != LINK_ADDRESS
                &&& super::physical::records(protocol.slot_values(), evidence.0@.front.index, hit.publication,
                    evidence.0@.front.point, evidence.0@.front.publication.unwrap())
                &&& result.unwrap() == super::physical::packed_item(hit.publication)
                &&& hit.publication.1@.value() == evidence.0@.front.word
                &&& hit.publication.1@.timestamp() == evidence.0@.front.read.timestamp
                &&& hit.publication.1@.message_view() == evidence.0@.front.read.message_view
                &&& hit.reload.rereads(evidence.0@.front)
                &&& hit.clear.before == hit.reload.after
                &&& final(reader)@ == (ReaderProgress {
                    ticket: old(reader)@.published + 1, published: old(reader)@.published + 1,
                    claim: None, loan_floor: None, seen: final(view)@, ..old(reader)@
                })
            },
            result.is_some() ==> evidence.0@.consumed.unwrap().clear.empties(evidence.0@.front, core::ptr::null_mut::<u8>()),
            result.is_some() ==> evidence.0@.consumed.unwrap().head.advances(
                sample, evidence.0@.consumed.unwrap().clear.after, final(view)@),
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
            let ghost index = shared.constant().index(reader@.published);
            assert(self.bounded_word() == shared.constant().window.cells[index as int]);
            self.bounded_word_is_tag();
            let tracked owned;
            let tracked claimed;
            let ghost acquire;
            let ghost entry = view@;
            let ghost prior = *reader;
            let tracked retained = if held.is_some() {
                Some(held.tracked_borrow().borrow_front_point())
            } else {
                None
            };
            let ghost previous = if held.is_some() { Some(held.unwrap().read()) } else { None };
            if held.is_some() {
                held.tracked_borrow().repeat_ready(protocol, *reader, view@);
                held.tracked_borrow().claimed_ticket(self, *reader);
            }
        }
        let observed = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view), Tracked(retained), Ghost(previous) => (Tracked(owned), Ghost(acquire), Tracked(claimed)) }
            self.ptr.claim_bounded::<CompactReadParts<T>, ()>()
        };
        proof_decl! { let ghost receipts; let tracked mut claim_out = claimed; }
        let result = if observed.addr() == 0 {
            proof! { receipts = PollReceipt { front: acquire, consumed: None }; }
            None
        } else {
            proof_decl! {
                let tracked readable;
                let ghost publication;
                if held.is_some() {
                    let tracked front = held.tracked_unwrap();
                    front.visible_later(entry, view@);
                    front.same_progress(self, protocol, prior, *reader);
                    publication = front.payload();
                    let tracked restored = front.restore(shared, credit.tracked_unwrap(), reader, self, protocol, view@);
                    let tracked (access, claim) = restored.access(self, protocol, *reader, view@);
                    readable = access;
                    claim_out = Some(claim);
                    CompactPublication::records_message(
                        protocol.slot_values(), index, publication, acquire.point, acquire.publication.unwrap());
                } else {
                    assert(owned.is_some());
                    let tracked packed = owned.tracked_unwrap();
                    publication = packed;
                    let tracked published = CompactPublication::unpack_recorded(
                        protocol.slot_values(), index, packed, acquire.point, acquire.publication.unwrap());
                    readable = published.access(self, acquire.point, *view);
                }
            }
            proof_decl! { let ghost reload_start = view@; let ghost reload_point; let ghost reload; }
            let raw = {
                proof_with! { Tracked(shared), Tracked(&*reader), Tracked(view), Ghost(acquire) => (Ghost(reload_point), Ghost(reload)) }
                self.ptr.reload_claimed::<CompactReadParts<T>, ()>()
            };
            proof_decl! {
                assert(reload_point.loc() == acquire.point.loc());
                assert(reload.timestamp == acquire.read.timestamp);
                let ghost clear_start = view@;
                let ghost compact_reload = CompactReload {
                    point: reload_point, word: raw, before: reload_start, after: clear_start, read: reload,
                };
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
            proof! {
                receipts = PollReceipt {
                    front: acquire,
                    consumed: Some(PollHit {
                        publication,
                        reload: compact_reload,
                        clear: SlotClear {
                            prior: clear.0, emptied: clear.1, before: clear_start, after: cleared_seen, write: clear.2,
                        },
                        head: HeadRelease {
                            prior: commit.0, published: commit.1, word: next,
                            before: cleared_seen, after: view@, write: commit.2,
                        },
                    }),
                };
            }
            Some(item)
        };
        proof_with! { |= (Ghost(receipts), Tracked(claim_out)) }
        result
    }
}
