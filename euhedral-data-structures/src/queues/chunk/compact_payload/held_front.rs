// verus: proven
//! Read access through the consumer-owned claimed word.

use super::CompactBoundedState;
use super::CompactRead;
use super::physical::{self, PublicationParts, packed_item};
use super::{CompactPointer, PointerSlot};
use crate::queues::chunk::front_selection::{compact_retains_front, front_repeat_ready};
use crate::queues::consumer_reader::ClaimedHistory;
use crate::queues::core::Core;
use crate::queues::verus::bounded_physical::FrontClaim;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::front_loan::{
    FrontWordLoan, restore_current, withdraw_current,
};
use crate::queues::verus::bounded_physical::{PhysicalInvariant, ReaderProgress};
use crate::queues::verus::front_history::FrontRead;
use crate::queues::verus::publication_registry::{ClaimedPublication, EnqueuedPublication};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::OpenInvariantCredit;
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
        &&& word.matches(reader)
        &&& reader@.loan_floor == Some(word.cell().1@)
        &&& claim.record().message == word.message()
        &&& Self::claim_facts(readable, claim, slot, reader, word.cell().0)
    }

    /// What the claim, the readable word and the reader say about the claimed slot, whoever holds the loan.
    pub(super) open spec fn claim_facts(
        readable: CompactRead<T>, claim: Claim<T>, slot: &PointerSlot<T>, reader: PhysicalReader,
        point: AtomicPointsTo<*mut u8>,
    ) -> bool {
        let record = claim.record();
        &&& record.ticket == reader@.published
        &&& record.ticket == reader@.ticket - 1
        &&& record.cell == slot.bounded_word()
        &&& record.cell == point.loc()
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
            Self::repeat_facts(read, word.cell().0, claim, protocol, reader),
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

    /// The payload the protocol recorded for the claimed publication.
    pub(super) closed spec fn payload(self) -> PublicationParts<T> { self.claim.record().payload }

    /// The reader the front is held against may be replaced by one with the same identity and progress.
    pub(super) proof fn same_progress(
        self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, before: PhysicalReader, after: PhysicalReader,
    )
        requires
            self.matches(slot, before), self.repeats(protocol, before),
            before.id() == after.id(), before@ == after@,
        ensures self.matches(slot, after), self.repeats(protocol, after),
    {
        self.word.matches_same_progress(before, after);
    }

    /// The front stays at its core for a reader of the same identity and progress.
    pub(in crate::queues) proof fn at_core_same_progress(
        self, core: &Core<T, PointerSlot<T>>, before: PhysicalReader, after: PhysicalReader,
    )
        requires self.at_core(core, before), before.id() == after.id(), before@ == after@,
        ensures self.at_core(core, after),
    {
        let protocol = core.compact_bounded_protocol();
        let index = (before@.published % protocol.window_key().cells.len() as int) as usize;
        self.word.matches_same_progress(before, after);
    }

    /// The Acquire that selected this front.
    pub(in crate::queues) closed spec fn read(self) -> FrontRead<*mut u8> { self.read }

    /// What a repeated selection of this front needs from the first one: the reader still
    /// holds the claim the first Acquire made, the front's word is on loan, and that Acquire
    /// read a published payload word of the head slot.
    pub(super) open spec fn repeat_facts(
        read: FrontRead<*mut u8>, point: AtomicPointsTo<*mut u8>, claim: Claim<T>,
        protocol: &CompactBoundedState<T>, reader: PhysicalReader,
    ) -> bool {
        &&& reader@.loaned()
        &&& Self::kept_facts(read, point, claim, protocol, reader)
    }

    /// The part of the repeat facts that does not depend on who holds the word: the first Acquire
    /// of the front, the claim it made and the payload the protocol recorded for it.
    pub(super) open spec fn kept_facts(
        read: FrontRead<*mut u8>, point: AtomicPointsTo<*mut u8>, claim: Claim<T>,
        protocol: &CompactBoundedState<T>, reader: PhysicalReader,
    ) -> bool {
        let key = protocol.shared_key();
        let index = key.index(reader@.published);
        &&& index < key.window.cells.len()
        &&& reader@.claim == Some(FrontClaim {
            slot: key.window.cells[index as int], stamp: read.read.timestamp,
            history: (key.claim_history)(read.point),
        })
        &&& read.at(key.window.cells[index as int], reader@.published, index, key.vacancy, read.before, read.after)
        &&& read.publication.is_some()
        &&& read.follows_vacancy_floor(reader@.seen)
        &&& read.point == point
        &&& (key.payload)(read.word)
        &&& read.publication == Some(claim.record().message)
        &&& read.ticket == claim.record().ticket
        &&& physical::records(protocol.slot_values(), index, claim.record().payload, read.point, read.publication.unwrap())
    }

    /// A repeated Acquire of the held front observes what the first one did.
    pub(in crate::queues) proof fn observes_repeat(
        tracked &self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader,
        next: FrontRead<*mut u8>,
    )
        requires
            self.matches(slot, reader), self.repeats(protocol, reader),
            next.point == self.read().point, next.ticket == self.read().ticket,
            next.publication == self.read().publication,
        ensures self.observed(next),
    {}

    /// The reader of a held front has claimed exactly the ticket of its published front.
    pub(in crate::queues) proof fn claimed_ticket(tracked &self, slot: &PointerSlot<T>, reader: PhysicalReader)
        requires self.matches(slot, reader),
        ensures reader@.ticket == reader@.published + 1,
    {}

    pub(in crate::queues) closed spec fn repeats(self, protocol: &CompactBoundedState<T>, reader: PhysicalReader) -> bool {
        Self::repeat_facts(self.read, self.word.cell().0, self.claim, protocol, reader)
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

    /// The front is given back: the reader keeps its claim and only the loan ends, so the word is back
    /// in the shared custody. The reader is still claimed, so it cannot be parked until the claim ends.
    pub(super) proof fn restore(
        tracked self, tracked shared: &PhysicalInvariant<PublicationParts<T>, (), *mut u8>,
        tracked credit: OpenInvariantCredit, tracked reader: &mut PhysicalReader,
        slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, view: ThreadView,
    ) -> (tracked restored: RestoredCompactFront<T>)
        requires
            shared.constant() == protocol.shared_key(),
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
            old(reader).id() == shared.constant().reader,
            self.matches(slot, *old(reader)), self.repeats(protocol, *old(reader)), self.visible(view),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { loan_floor: None, ..old(reader)@ }),
            restored.keeps(slot, protocol, *final(reader)), restored.visible(view),
            restored.item() == self.item(), restored.read() == self.read(), restored.registry() == self.registry(),
            restored.payload() == self.payload(),
        opens_invariants [shared.namespace()]
    {
        let ghost point = self.read.point;
        assert(self.word.cell().0 == point);
        assert(reader@.claim.unwrap().history == ClaimedHistory::Pointer(Ghost(point)));
        let tracked Self { word, readable, claim, read } = self;
        restore_current(shared, credit, reader, word);
        RestoredCompactFront { readable, claim, read }
    }
}

/// A claimed front whose word is back in the shared custody.
#[verifier::reject_recursive_types(T)]
pub tracked struct RestoredCompactFront<T> {
    tracked readable: CompactRead<T>,
    tracked claim: Claim<T>,
    ghost read: FrontRead<*mut u8>,
}

impl<T: CompactPointer> RestoredCompactFront<T> {
    pub(super) closed spec fn keeps(
        self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader,
    ) -> bool {
        &&& !reader@.loaned()
        &&& HeldCompactFront::claim_facts(self.readable, self.claim, slot, reader, self.read.point)
        &&& HeldCompactFront::kept_facts(self.read, self.read.point, self.claim, protocol, reader)
    }

    pub(super) closed spec fn visible(self, view: ThreadView) -> bool {
        &&& crate::queues::verus::sp_credit::sees_latest(self.read.point, view, self.readable.stamp())
        &&& view.contains(self.readable.required_view())
        &&& view.contains(self.read.after)
    }

    pub(super) closed spec fn item(self) -> T { self.readable.item() }

    pub(super) closed spec fn read(self) -> FrontRead<*mut u8> { self.read }

    /// The readable word and the claim, for the poll that consumes the front.
    pub(super) proof fn access(
        tracked self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader,
        view: ThreadView,
    ) -> (tracked out: (CompactRead<T>, Claim<T>))
        requires self.keeps(slot, protocol, reader), self.visible(view),
        ensures
            out.0.matches(slot, self.read().point), out.0.raw() == self.read().word,
            view.contains(out.0.required_view()), out.0.item() == packed_item(out.1.record().payload),
            out.1.record().payload == self.payload(),
            out.0.item() == self.item(),
            physical::records(protocol.slot_values(), protocol.shared_key().index(reader@.published),
                out.1.record().payload, self.read().point, self.read().publication.unwrap()),
            out.1.registry() == self.registry(),
            out.1.record().ticket == self.read().ticket,
            out.1.record().cell == self.read().point.loc(),
            Some(out.1.record().message) == self.read().publication,
    {
        (self.readable, self.claim)
    }

    pub(super) closed spec fn payload(self) -> PublicationParts<T> { self.claim.record().payload }

    pub(super) closed spec fn registry(self) -> InstanceId { self.claim.registry() }

    /// The next peek or poll takes the loan again and finds the same front.
    pub(super) proof fn reissue(
        tracked self, tracked shared: &PhysicalInvariant<PublicationParts<T>, (), *mut u8>,
        tracked credit: OpenInvariantCredit, tracked reader: &mut PhysicalReader,
        slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, view: ThreadView,
    ) -> (tracked held: HeldCompactFront<T>)
        requires
            shared.constant() == protocol.shared_key(),
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
            old(reader).id() == shared.constant().reader,
            self.keeps(slot, protocol, *old(reader)), self.visible(view),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { loan_floor: final(reader)@.loan_floor, ..old(reader)@ }),
            final(reader)@.loaned(),
            held.matches(slot, *final(reader)), held.visible(view), held.repeats(protocol, *final(reader)),
            held.item() == self.item(), held.read() == self.read(), held.registry() == self.registry(),
        opens_invariants [shared.namespace()]
    {
        let ghost point = self.read.point;
        let tracked word = withdraw_current(shared, credit, reader);
        assert(word.cell().0 == point);
        assert(word.message() == self.claim.record().message);
        let ghost read = self.read;
        let tracked Self { readable, claim, read: _ } = self;
        HeldCompactFront::pack(word, readable, claim, slot, *reader, view, read, protocol)
    }
}

} // verus!
