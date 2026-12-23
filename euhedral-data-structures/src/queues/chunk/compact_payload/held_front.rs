// verus: proven
//! Read access through the consumer-owned claimed word.

use super::CompactRead;
use super::physical::{PublicationParts, packed_item};
use super::{CompactPointer, PointerSlot};
use crate::queues::consumer_reader::ClaimedHistory;
use crate::queues::core::Core;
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
    ) -> (tracked held: Self)
        requires Self::records_claim(word, readable, claim, slot, reader),
            crate::queues::verus::sp_credit::sees_latest(word.cell().0, view, readable.stamp()),
            view.contains(readable.required_view()),
        ensures held.matches(slot, reader), held.visible(view), held.item() == readable.item(),
            held.registry() == claim.registry(),
            held.point() == word.cell().0, held.message() == claim.record().message,
            held.ticket() == claim.record().ticket, held.describes_claim_record(),
    {
        Self { word, readable, claim }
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
        crate::queues::verus::sp_credit::sees_latest(self.word.cell().0, view, self.readable.stamp())
            && view.contains(self.readable.required_view())
    }

    pub(super) closed spec fn point(self) -> AtomicPointsTo<*mut u8> { self.word.cell().0 }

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
