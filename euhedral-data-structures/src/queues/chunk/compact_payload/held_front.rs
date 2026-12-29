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
use crate::queues::verus::bounded_physical::front_loan::{
    FrontWordLoan, restore_current, withdraw_current,
};
use crate::queues::verus::bounded_physical::{PhysicalInvariant, ReaderProgress};
use crate::queues::verus::bounded_physical::{PhysicalKey, PhysicalReader};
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
        &&& Self::claim_at(readable, claim, slot, reader@.published, reader@.claim, point)
        &&& claim.record().ticket == reader@.ticket - 1
    }

    /// The part of the claim facts that a parked front keeps: the published ticket and the reader's
    /// claim are named, so the facts do not depend on a reader.
    pub(super) open spec fn claim_at(
        readable: CompactRead<T>, claim: Claim<T>, slot: &PointerSlot<T>, published: int,
        front: Option<FrontClaim>, point: AtomicPointsTo<*mut u8>,
    ) -> bool {
        let record = claim.record();
        &&& record.ticket == published
        &&& record.cell == slot.bounded_word()
        &&& record.cell == point.loc()
        &&& point.hist().is_max_timestamp(record.message.stamp)
        &&& point.hist().get(record.message.stamp) == Some((record.message.word, record.message.message))
        &&& front matches Some(front)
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
        read.point.covers_later(readable.stamp(), read.after, view);
        Self { word, readable, claim, read }
    }

    pub(in crate::queues) closed spec fn registry(self) -> InstanceId { self.claim.registry() }

    /// The front is the one of this reader at the protocol's slots, with no core.
    pub(in crate::queues) closed spec fn at_protocol(self, protocol: &CompactBoundedState<T>, reader: PhysicalReader) -> bool {
        let index = (reader@.published % protocol.window_key().cells.len() as int) as usize;
        &&& protocol.matches_physical_slots()
        &&& reader.id() == protocol.reader_id()
        &&& index < protocol.slot_values().len()
        &&& self.matches(&protocol.slot_values()[index as int], reader)
        &&& self.registry() == protocol.registry_id()
    }

    pub(in crate::queues) closed spec fn at_core(self, core: &Core<T, PointerSlot<T>>, reader: PhysicalReader) -> bool {
        &&& !core.without_bounded_protocol()
        &&& core.compact_bounded_protocol().matches_core(core)
        &&& self.at_protocol(&core.compact_bounded_protocol(), reader)
    }

    /// The front a held handle gives back when it drops: the exact front the reader has claimed,
    /// again at the protocol's slots, and visible to the dropping thread.
    pub(in crate::queues) closed spec fn held_ready_at(
        self, protocol: &CompactBoundedState<T>, reader: PhysicalReader, view: ThreadView,
    ) -> bool {
        &&& self.at_protocol(protocol, reader)
        &&& self.repeats(protocol, reader)
        &&& self.visible(view)
    }

    /// A later view of the dropping thread still sees the front ready to give back.
    pub(in crate::queues) proof fn held_ready_later(
        self, protocol: &CompactBoundedState<T>, reader: PhysicalReader, earlier: ThreadView, later: ThreadView,
    )
        requires self.held_ready_at(protocol, reader, earlier), later.contains(earlier),
        ensures self.held_ready_at(protocol, reader, later),
    {
        self.visible_later(earlier, later);
    }

    pub(in crate::queues) proof fn held_ready_from_core(
        self, core: &Core<T, PointerSlot<T>>, reader: PhysicalReader, view: ThreadView,
    )
        requires
            self.at_core(core, reader), self.repeats(&core.compact_bounded_protocol(), reader), self.visible(view),
        ensures self.held_ready_at(&core.compact_bounded_protocol(), reader, view),
    {}

    pub(in crate::queues::chunk) proof fn held_ready_parts(
        self, protocol: &CompactBoundedState<T>, reader: PhysicalReader, view: ThreadView,
    )
        requires self.held_ready_at(protocol, reader, view),
        ensures
            protocol.matches_physical_slots(), reader.id() == protocol.reader_id(),
            ({
                let index = protocol.shared_key().index(reader@.published);
                &&& index < protocol.slot_values().len()
                &&& self.matches(&protocol.slot_values()[index as int], reader)
            }),
            self.registry() == protocol.registry_id(),
            self.repeats(protocol, reader), self.visible(view),
    {
        protocol.registry_matches_key();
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
    )
        requires
            !core.without_bounded_protocol(), core.compact_bounded_protocol().matches_core(core),
            reader.id() == core.compact_bounded_protocol().reader_id(), self.matches(slot, reader),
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
        &&& self.word.cell().0.covers_messages(self.readable.stamp(), view)
    }

    /// A later view of the same thread still sees the held front.
    pub(in crate::queues) proof fn visible_later(self, earlier: ThreadView, later: ThreadView)
        requires self.visible(earlier), later.contains(earlier),
        ensures self.visible(later),
    {
        self.word.cell().0.covers_later(self.readable.stamp(), earlier, later);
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
        Self::kept_at(
            protocol.shared_key(), protocol.slot_values(), read, point, claim,
            reader@.published, reader@.claim, reader@.seen,
        )
    }

    /// The first Acquire of a front against the protocol's key and slots, for a reader that has
    /// published `published`, holds `front` and has seen `seen`. A parked front keeps exactly this.
    pub(super) open spec fn kept_at(
        key: PhysicalKey<PublicationParts<T>, (), *mut u8>, slots: Seq<PointerSlot<T>>,
        read: FrontRead<*mut u8>, point: AtomicPointsTo<*mut u8>, claim: Claim<T>,
        published: int, front: Option<FrontClaim>, seen: ThreadView,
    ) -> bool {
        let index = key.index(published);
        &&& index < key.window.cells.len()
        &&& front == Some(FrontClaim {
            slot: key.window.cells[index as int], stamp: read.read.timestamp,
            history: (key.claim_history)(read.point),
        })
        &&& read.at(key.window.cells[index as int], published, index, key.vacancy, read.before, read.after)
        &&& read.publication.is_some()
        &&& read.follows_vacancy_floor(seen)
        &&& read.point == point
        &&& (key.payload)(read.word)
        &&& claim.ready(claim.record().message.message)
        &&& read.publication == Some(claim.record().message)
        &&& read.ticket == claim.record().ticket
        &&& physical::records(slots, index, claim.record().payload, read.point, read.publication.unwrap())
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
            out.0.covers_messages(out.1.stamp(), view),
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
            shared.is_bounded(),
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
    pub(in crate::queues::chunk) closed spec fn keeps(
        self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader,
    ) -> bool {
        &&& !reader@.loaned()
        &&& HeldCompactFront::claim_facts(self.readable, self.claim, slot, reader, self.read.point)
        &&& HeldCompactFront::kept_facts(self.read, self.read.point, self.claim, protocol, reader)
    }

    pub(in crate::queues::chunk) closed spec fn visible(self, view: ThreadView) -> bool {
        &&& crate::queues::verus::sp_credit::sees_latest(self.read.point, view, self.readable.stamp())
        &&& view.contains(self.readable.required_view())
        &&& view.contains(self.read.after)
    }

    pub(in crate::queues::chunk) closed spec fn item(self) -> T { self.readable.item() }

    pub(in crate::queues::chunk) closed spec fn read(self) -> FrontRead<*mut u8> { self.read }

    pub(in crate::queues::chunk) closed spec fn ticket(self) -> int { self.claim.record().ticket }

    /// The front's publication is the one the registry enqueued at its ticket.
    pub(in crate::queues::chunk) proof fn agrees_with(
        tracked &self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader,
        tracked enqueue: &EnqueuedPublication<PublicationParts<T>, *mut u8>,
    )
        requires
            self.keeps(slot, protocol, reader),
            self.registry() == enqueue.registry(), self.ticket() == enqueue.record().ticket,
        ensures
            self.payload() == enqueue.record().payload,
            self.item() == packed_item(enqueue.record().payload),
    {
        self.claim.agrees_with(enqueue);
        assert(HeldCompactFront::claim_facts(self.readable, self.claim, slot, reader, self.read.point));
    }

    /// Takes the front apart for parking. The readable word and the claim keep the facts `keeps`
    /// and `visible` state, so the parked packet can rebuild the front from them.
    pub(super) proof fn into_parts(
        tracked self, slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader,
        view: ThreadView,
    ) -> (tracked parts: (CompactRead<T>, Claim<T>, Ghost<FrontRead<*mut u8>>))
        requires self.keeps(slot, protocol, reader), self.visible(view),
        ensures
            !reader@.loaned(),
            parts.2@ == self.read(),
            HeldCompactFront::claim_facts(parts.0, parts.1, slot, reader, parts.2@.point),
            HeldCompactFront::kept_facts(parts.2@, parts.2@.point, parts.1, protocol, reader),
            crate::queues::verus::sp_credit::sees_latest(parts.2@.point, view, parts.0.stamp()),
            view.contains(parts.0.required_view()), view.contains(parts.2@.after),
            parts.1.registry() == self.registry(), parts.0.item() == self.item(),
    {
        (self.readable, self.claim, Ghost(self.read))
    }

    /// The pieces of a front, as `into_parts` gave them, are a restored front again.
    pub(super) proof fn rebuild(
        tracked readable: CompactRead<T>, tracked claim: Claim<T>, read: FrontRead<*mut u8>,
        slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, reader: PhysicalReader, view: ThreadView,
    ) -> (tracked restored: Self)
        requires
            !reader@.loaned(),
            HeldCompactFront::claim_facts(readable, claim, slot, reader, read.point),
            HeldCompactFront::kept_facts(read, read.point, claim, protocol, reader),
            crate::queues::verus::sp_credit::sees_latest(read.point, view, readable.stamp()),
            view.contains(readable.required_view()), view.contains(read.after),
        ensures
            restored.keeps(slot, protocol, reader), restored.visible(view),
            restored.read() == read, restored.registry() == claim.registry(),
            restored.item() == readable.item(), restored.payload() == claim.record().payload,
            restored.ticket() == claim.record().ticket,
    {
        Self { readable, claim, read }
    }

    /// The readable word and the claim, for the poll that consumes the front.
    pub(in crate::queues::chunk) proof fn access(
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

    pub(in crate::queues::chunk) closed spec fn payload(self) -> PublicationParts<T> { self.claim.record().payload }

    pub(in crate::queues::chunk) closed spec fn registry(self) -> InstanceId { self.claim.registry() }

    /// The next peek or poll takes the loan again and finds the same front.
    pub(in crate::queues::chunk) proof fn reissue(
        tracked self, tracked shared: &PhysicalInvariant<PublicationParts<T>, (), *mut u8>,
        tracked credit: OpenInvariantCredit, tracked reader: &mut PhysicalReader,
        slot: &PointerSlot<T>, protocol: &CompactBoundedState<T>, view: ThreadView,
    ) -> (tracked held: HeldCompactFront<T>)
        requires
            shared.is_bounded(),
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

    /// The front reissued to the reader of the core's published slot: the held front of that core.
    pub(in crate::queues::chunk) proof fn reissue_in(
        tracked self, tracked shared: &PhysicalInvariant<PublicationParts<T>, (), *mut u8>,
        tracked credit: OpenInvariantCredit, tracked reader: &mut PhysicalReader,
        core: &Core<T, PointerSlot<T>>, view: ThreadView,
    ) -> (tracked held: HeldCompactFront<T>)
        requires
            shared.is_bounded(),
            !core.without_bounded_protocol(), core.compact_bounded_protocol().matches_core(core),
            shared.constant() == core.compact_bounded_protocol().shared_key(),
            shared.constant().claim_history == (|point: AtomicPointsTo<*mut u8>| ClaimedHistory::Pointer(Ghost(point))),
            old(reader).id() == core.compact_bounded_protocol().reader_id(),
            old(reader).id() == shared.constant().reader,
            ({
                let protocol = core.compact_bounded_protocol();
                let index = protocol.shared_key().index(old(reader)@.published);
                &&& index < protocol.slot_values().len()
                &&& self.keeps(&protocol.slot_values()[index as int], &protocol, *old(reader))
                &&& Some(self.registry()) == protocol.shared_key().registry
            }),
            self.visible(view),
        ensures
            final(reader).id() == old(reader).id(),
            final(reader)@ == (ReaderProgress { loan_floor: final(reader)@.loan_floor, ..old(reader)@ }),
            final(reader)@.loaned(),
            held.at_core(core, *final(reader)), held.visible(view),
            held.repeats(&core.compact_bounded_protocol(), *final(reader)),
            held.item() == self.item(),
        opens_invariants [shared.namespace()]
    {
        let ghost protocol = core.compact_bounded_protocol();
        let ghost index = protocol.shared_key().index(reader@.published);
        protocol.registry_matches_key();
        let tracked held = self.reissue(shared, credit, reader, &protocol.slot_values()[index as int], &protocol, view);
        held.bind_core(core, *reader, &protocol.slot_values()[index as int]);
        held
    }

    /// Converts a restored legacy parked compact front into a unified SPSC `ParkedFrontEntry`.
    pub(in crate::queues::chunk) proof fn into_spsc_held_front(
        tracked self,
        slots: Seq<PointerSlot<T>>,
        tracked protocol: &CompactBoundedState<T>,
        reader: PhysicalReader,
        view: ThreadView,
    ) -> (tracked entry: crate::queues::verus::spsc_front_park::ParkedFrontEntry<
        CompactRead<T>,
        PublicationParts<T>,
        *mut u8,
    >)
        requires
            slots == protocol.slot_values(),
            slots.len() <= usize::MAX,
            protocol.matches_physical_slots(),
            reader.id() == protocol.reader_id(),
            0 <= reader@.published,
            protocol.shared_key().index(reader@.published) < slots.len(),
            self.keeps(&slots[protocol.shared_key().index(reader@.published) as int], protocol, reader),
            self.visible(view),
            Some(self.registry()) == protocol.shared_key().registry,
        ensures
            entry.ticket == reader@.published,
            entry.index == protocol.shared_key().index(reader@.published),
            physical::compact_parked_front_valid(
                slots, protocol.registry_id(), reader@.claim.unwrap(), view, entry,
            ),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        protocol.registry_matches_key();
        let tracked _ = protocol.borrow_slots_physical();
        let ghost key = protocol.shared_key();
        let ghost idx = key.index(reader@.published);
        assert(key.window.cells.len() == slots.len());
        assert(key.vacancy == core::ptr::null_mut::<u8>());
        assert(0 <= reader@.published % (slots.len() as int) < slots.len() as int) by (nonlinear_arith)
            requires slots.len() > 0;
        assert(idx as int == reader@.published % (slots.len() as int));
        let tracked (readable, claim, Ghost(read)) =
            self.into_parts(&slots[idx as int], protocol, reader, view);
        let ghost msg = read.publication.unwrap();
        let tracked entry = crate::queues::verus::spsc_front_park::ParkedFrontEntry {
            readable,
            claim,
            ticket: reader@.published,
            index: idx,
            point: read.point,
            empty_stamp: read.empty,
            message: msg,
            seen: view,
            was_republished: false,
        };
        assert(slots[idx as int].bounded_word() == slots[idx as int].ptr.loc()) by {
            slots[idx as int].bounded_word_is_tag();
        };
        assert(key.window.cells[idx as int] == slots[idx as int].ptr.loc());
        read.point.covers_later(msg.stamp, read.after, view);
        ThreadView::contains_refl(msg.message);
        physical::prove_compact_parked_front(
            slots, protocol.registry_id(), reader@.claim.unwrap(), view, entry,
        );
        entry
    }
}

} // verus!
