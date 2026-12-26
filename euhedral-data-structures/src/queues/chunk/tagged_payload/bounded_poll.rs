// verus: proven
//! A bounded poll from the selected slot through its original head Release.

use super::{EMPTY, TaggedSlot};
use crate::queues::chunk::boxed_storage::{TaggedReadParts, TaggedVacancy};
use crate::queues::core::Core;
use crate::queues::sp_access::QueueWord;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::publication_registry::ClaimedPublication;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{FULL, PublishedValue, TaggedBoundedState};
#[cfg(verus_keep_ghost)]
use crate::queues::role_access::RoleRight;
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{HeadCursor, HeadSample};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::{PhysicalReader, ReaderProgress};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::poll::{HeadRelease, PollHit, PollReceipt, SlotClear};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};

verus! {
broadcast use group_thread_view_axioms;
}

#[verus_verify]
impl<T> TaggedSlot<T> {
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
        with Tracked(protocol): Tracked<&TaggedBoundedState<T>>, Tracked(role): Tracked<&RoleRight>,
            Tracked(reader): Tracked<&mut PhysicalReader>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(cursor): Tracked<HeadCursor>, Ghost(sample): Ghost<HeadSample>
            -> evidence: (Ghost<PollReceipt<TaggedReadParts<T>, u8, ()>>,
                Tracked<Option<ClaimedPublication<TaggedReadParts<T>, u8>>>)
        requires
            protocol.matches_core(core), role.matches(&core.role_fields().consumer_flag()),
            old(view)@.contains(role.required_view()), old(view)@.contains(old(reader)@.seen),
            old(view)@.contains(sample.after), old(reader).id() == protocol.reader_id(),
            old(reader)@.at_published_head(), !old(reader)@.republished, !old(reader)@.front_parked, !old(reader)@.parked,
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
            evidence.0@.front.at(self.state.loc(), old(reader)@.ticket,
                (old(reader)@.ticket % protocol.window_key().cells.len() as int) as usize,
                EMPTY, old(view)@, evidence.0@.front.after),
            evidence.0@.front.follows_vacancy_floor(old(reader)@.seen),
            result.is_none() == evidence.0@.front.publication.is_none(),
            result.is_none() == evidence.0@.consumed.is_none(),
            result.is_none() == evidence.1@.is_none(),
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
                &&& evidence.0@.front.word == FULL
                &&& super::physical::records(protocol.slot_values(), evidence.0@.front.index, hit.publication,
                    evidence.0@.front.point, evidence.0@.front.publication.unwrap())
                &&& result.unwrap() == hit.publication.0.value().value()
                &&& hit.publication.0.value().id() == self.value.id()
                &&& hit.publication.1@.1 == evidence.0@.front.point.loc()
                &&& hit.publication.1@.0.timestamp == evidence.0@.front.read.timestamp
                &&& hit.publication.1@.0.message_view == evidence.0@.front.read.message_view
                &&& final(reader)@ == (ReaderProgress {
                    ticket: old(reader)@.ticket + 1, published: old(reader)@.published + 1,
                    seen: final(view)@, ..old(reader)@
                })
            },
            result.is_some() ==> evidence.0@.consumed.unwrap().clear.empties(evidence.0@.front, EMPTY),
            result.is_some() ==> evidence.0@.consumed.unwrap().head.advances(
                sample, evidence.0@.consumed.unwrap().clear.after, final(view)@),
        opens_invariants [protocol.namespace()]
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
            let tracked claimed;
            let ghost acquire;
        }
        let observed = {
            proof_with! { Tracked(shared), Tracked(reader), Tracked(view) => (Tracked(owned), Ghost(acquire), Tracked(claimed)) }
            self.state
                .claim_bounded::<TaggedReadParts<T>, TaggedVacancy<T>>()
        };
        proof_decl! { let ghost receipts; }
        let result = if observed == EMPTY {
            proof! { receipts = PollReceipt { front: acquire, consumed: None }; }
            None
        } else {
            proof_decl! {
                assert(owned.is_some());
                let tracked packed = owned.tracked_unwrap();
                let ghost publication = packed;
                let tracked published = PublishedValue::unpack_recorded(
                    protocol.slot_values(), index, packed, acquire.point, acquire.publication.unwrap());
                let tracked readable = published.access(self, acquire.point, *view);
            }
            proof_decl! { let tracked mut permission = readable.value; }
            let item = {
                proof_with! { Tracked(&mut permission) }
                self.value.take()
            };
            proof_decl! {
                let tracked (vacancy, next) = euhedral_weak_memory::thread_view::ViewAt::new_incl(permission, *view);
                *view = next;
                let ghost clear_start = view@;
                let ghost clear;
            }
            // SAFETY: The exclusive front owner just moved the value out of this cell.
            unsafe {
                proof_with! {
                    Tracked(shared), Tracked(reader), Tracked(view), Ghost(acquire),
                    Tracked(vacancy), Ghost(protocol.slot_values()) => Ghost(clear)
                }
                self.state.clear_claimed::<T, TaggedReadParts<T>>();
            }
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
                    .sc_commit_bounded_head::<TaggedReadParts<T>, TaggedVacancy<T>, u8>(next);
            }
            proof! {
                receipts = PollReceipt {
                    front: acquire,
                    consumed: Some(PollHit {
                        publication,
                        reload: (),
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
        proof_with! { |= (Ghost(receipts), Tracked(claimed)) }
        result
    }
}
