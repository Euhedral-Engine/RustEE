// verus: proven
//! Read access through the consumer-owned claimed word.

use super::CompactBoundedState;
use super::CompactRead;
use super::physical::{PublicationParts, packed_item};
use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::front_selection::{compact_retains_front, front_repeat_ready};
use crate::queues::consumer_reader::ClaimedHistory;
use crate::queues::core::Core;
use crate::queues::verus::bounded_physical::FrontClaim;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::front_loan::FrontWordLoan;
use crate::queues::verus::front_history::FrontRead;
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

verus! {

pub(super) type Claim<T> = ClaimedPublication<PublicationParts<T>, *mut u8>;

#[verifier::reject_recursive_types(T)]
pub tracked struct HeldCompactFront<T> {
    tracked word: FrontWordLoan<*mut u8>,
    tracked readable: CompactRead<T>,
    tracked claim: Claim<T>,
    ghost read: FrontRead<*mut u8>,
}

impl<T: CompactPointer> HeldCompactFront<T> {
    pub(in crate::queues) closed spec fn matches(self, slot: &PointerSlot<T>, reader: PhysicalReader) -> bool {
        Self::records_claim(self.word, self.readable, self.claim, slot, reader)
    }

    pub(super) open spec fn records_claim(
        word: FrontWordLoan<*mut u8>, readable: CompactRead<T>, claim: Claim<T>,
        slot: &PointerSlot<T>, reader: PhysicalReader,
    ) -> bool {
        let point = word.cell().0;
        let record = claim.record();
        &&& word.matches(reader)
        &&& reader@.loan_floor == Some(word.cell().1@)
        &&& record.ticket == reader@.published
        &&& record.ticket == reader@.ticket - 1
        &&& record.cell == slot.bounded_word()
        &&& record.cell == point.loc()
        &&& record.message == word.message()
        &&& point.hist().is_max_timestamp(record.message.stamp)
        &&& point.hist().get(record.message.stamp) == Some((record.message.word, record.message.message))
        &&& reader@.claim matches Some(front)
        &&& front.history == ClaimedHistory::Pointer(Ghost(point))
        &&& readable.matches(slot, point)
        &&& readable.raw() == record.message.word
        &&& readable.stamp() == record.message.stamp
        &&& readable.required_view() == record.message.message
        &&& readable.item() == packed_item(record.payload)
    }

    pub(super) proof fn pack(
        tracked word: FrontWordLoan<*mut u8>, tracked readable: CompactRead<T>, tracked claim: Claim<T>,
        slot: &PointerSlot<T>, reader: PhysicalReader, view: euhedral_weak_memory::thread_view::ThreadView,
        read: FrontRead<*mut u8>, protocol: &CompactBoundedState<T>,
    ) -> (tracked held: Self)
        requires Self::records_claim(word, readable, claim, slot, reader),
            crate::queues::verus::sp_credit::sees_latest(word.cell().0, view, readable.stamp()),
            view.contains(readable.required_view()), view.contains(read.after),
            Self::repeat_facts(read, word.cell().0, protocol, reader),
        ensures held.matches(slot, reader), held.visible(view), held.item() == readable.item(),
            held.repeats(protocol, reader), held.read() == read,
            held.registry() == claim.registry(),
            held.point() == word.cell().0, held.message() == claim.record().message,
            held.ticket() == claim.record().ticket, held.describes_claim_record(),
    {
        Self { word, readable, claim, read }
    }

    pub(in crate::queues) closed spec fn registry(self) -> InstanceId { self.claim.registry() }

    pub(in crate::queues) closed spec fn at_core(self, core: &Core<T, PointerSlot<T>>, reader: PhysicalReader) -> bool {
        &&& !core.without_bounded_protocol()
        &&& {
            let protocol = core.compact_bounded_protocol();
            let index = (reader@.published % protocol.window_key().cells.len() as int) as usize;
            &&& protocol.matches_core(core)
            &&& reader.id() == protocol.reader_id()
            &&& index < protocol.slot_values().len()
            &&& self.matches(&protocol.slot_values()[index as int], reader)
            &&& self.registry() == protocol.registry_id()
        }
    }

    pub(in crate::queues) proof fn project_core(
        self, core: &Core<T, PointerSlot<T>>, reader: PhysicalReader,
    )
        requires self.at_core(core, reader),
        ensures ({
            let protocol = core.compact_bounded_protocol();
            let index = (reader@.published % protocol.window_key().cells.len() as int) as usize;
            &&& protocol.matches_core(core)
            &&& reader.id() == protocol.reader_id()
            &&& index < protocol.slot_values().len()
            &&& self.matches(&protocol.slot_values()[index as int], reader)
            &&& self.registry() == protocol.registry_id()
        }),
    {}

    pub(super) proof fn bind_core(
        self, core: &Core<T, PointerSlot<T>>, reader: PhysicalReader, slot: &PointerSlot<T>,
        read: FrontRead<*mut u8>,
    )
        requires
            !core.without_bounded_protocol(), core.compact_bounded_protocol().matches_core(core),
            reader.id() == core.compact_bounded_protocol().reader_id(), self.matches(slot, reader),
            self.observed(read),
            ({
                let protocol = core.compact_bounded_protocol();
                let index = (reader@.published % protocol.window_key().cells.len() as int) as usize;
                &&& index < protocol.slot_values().len()
                &&& *slot == protocol.slot_values()[index as int]
                &&& self.registry() == protocol.registry_id()
            }),
        ensures self.at_core(core, reader),
    {}

    pub(in crate::queues) closed spec fn observed(self, read: FrontRead<*mut u8>) -> bool {
        &&& self.describes_claim_record()
        &&& self.point() == read.point
        &&& self.ticket() == read.ticket
        &&& read.publication == Some(self.message())
    }

    pub(in crate::queues::chunk) proof fn agree_with_publication(
        tracked &self, tracked enqueue: &EnqueuedPublication<PublicationParts<T>, *mut u8>,
        read: FrontRead<*mut u8>,
    )
        requires
            self.observed(read), self.registry() == enqueue.registry(),
            read.ticket == enqueue.record().ticket,
        ensures
            self.item() == packed_item(enqueue.record().payload),
            read.point.loc() == enqueue.record().cell,
            read.publication == Some(enqueue.record().message),
    {
        self.claim.agrees_with(enqueue);
    }

    pub(super) closed spec fn describes_claim_record(self) -> bool {
        self.item() == packed_item(self.claim.record().payload) && self.point().loc() == self.claim.record().cell
    }

    pub(super) proof fn bind_read(self, read: FrontRead<*mut u8>)
        requires self.describes_claim_record(), self.point() == read.point, self.ticket() == read.ticket,
            read.publication == Some(self.message()),
        ensures self.observed(read),
    {}

    pub(super) closed spec fn ticket(self) -> int { self.claim.record().ticket }

    pub(super) closed spec fn message(self) -> crate::queues::verus::front_history::FrontMessage<*mut u8> {
        self.claim.record().message
    }

    pub(in crate::queues) closed spec fn item(self) -> T { self.readable.item() }

    pub(in crate::queues) closed spec fn visible(self, view: euhedral_weak_memory::thread_view::ThreadView) -> bool {
        &&& crate::queues::verus::sp_credit::sees_latest(self.word.cell().0, view, self.readable.stamp())
        &&& view.contains(self.readable.required_view())
        &&& view.contains(self.read.after)
    }

    /// A later view of the same thread still sees the held front.
    pub(in crate::queues) proof fn visible_later(self, earlier: ThreadView, later: ThreadView)
        requires self.visible(earlier), later.contains(earlier),
        ensures self.visible(later),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        broadcast use euhedral_weak_memory::atomic_weak::AtomicPointsTo::get_timestamp_monotonic;
    }

    /// The Acquire that selected this front.
    pub(in crate::queues) closed spec fn read(self) -> FrontRead<*mut u8> { self.read }

    /// What a repeated selection of this front needs from the first one: the reader still
    /// holds the claim the first Acquire made, and that Acquire read a published payload word
    /// of the head slot.
    pub(super) open spec fn repeat_facts(
        read: FrontRead<*mut u8>, point: AtomicPointsTo<*mut u8>, protocol: &CompactBoundedState<T>,
        reader: PhysicalReader,
    ) -> bool {
        let key = protocol.shared_key();
        let index = key.index(reader@.published);
        &&& index < key.window.cells.len()
        &&& reader@.loaned()
        &&& reader@.claim == Some(FrontClaim {
            slot: key.window.cells[index as int], stamp: read.read.timestamp,
            history: (key.claim_history)(read.point),
        })
        &&& read.at(key.window.cells[index as int], reader@.published, index, key.vacancy, read.before, read.after)
        &&& read.publication.is_some()
        &&& read.follows_vacancy_floor(reader@.seen)
        &&& read.point == point
        &&& (key.payload)(read.word)
    }

    pub(in crate::queues) closed spec fn repeats(self, protocol: &CompactBoundedState<T>, reader: PhysicalReader) -> bool {
        Self::repeat_facts(self.read, self.word.cell().0, protocol, reader)
    }

    /// The held front is the retained front of a repeated selection of the same slot.
    pub(super) proof fn repeat_ready(
        tracked &self, protocol: &CompactBoundedState<T>, reader: PhysicalReader, view: ThreadView,
    )
        requires self.repeats(protocol, reader), self.visible(view),
        ensures ({
            let key = protocol.shared_key();
            front_repeat_ready::<PointerSlot<T>>(
                key, key.window.cells[key.index(reader@.published) as int], reader, view,
                Some(&self.point()), Some(self.read()))
        }),
    {
        compact_retains_front::<T>();
    }

    /// The reader the front matches may be replaced by one with the same identity and progress.
    pub(in crate::queues) proof fn matches_same_progress(
        self, slot: &PointerSlot<T>, before: PhysicalReader, after: PhysicalReader,
    )
        requires self.matches(slot, before), before.id() == after.id(), before@ == after@,
        ensures self.matches(slot, after),
    {
        self.word.matches_same_progress(before, after);
    }

    pub(in crate::queues) proof fn borrow_front_point<'a>(tracked &'a self)
        -> (tracked point: &'a AtomicPointsTo<*mut u8>)
        ensures *point == self.point(),
    {
        self.word.borrow_point()
    }

    pub(in crate::queues) closed spec fn point(self) -> AtomicPointsTo<*mut u8> { self.word.cell().0 }

    pub(super) proof fn borrow<'a>(
        tracked &'a self, slot: &PointerSlot<T>, tracked reader: &PhysicalReader, view: ThreadView,
    ) -> (tracked out: (&'a AtomicPointsTo<*mut u8>, &'a CompactRead<T>))
        requires self.matches(slot, *reader), self.visible(view),
        ensures
            *out.0 == self.point(),
            out.1.matches(slot, *out.0), out.1.item() == self.item(),
            crate::queues::verus::sp_credit::sees_latest(*out.0, view, out.1.stamp()),
            view.contains(out.1.required_view()),
            out.0.hist().is_max_timestamp(out.1.stamp()),
            out.0.hist().get(out.1.stamp()) == Some((out.1.raw(), out.1.required_view())),
    {
        (self.word.borrow_point(), &self.readable)
    }
}

} // verus!
