// verus: proven
//! Exact admission and lock-free checkout of reusable slots.

#[cfg(verus_keep_ghost)]
use super::super::banked_lifo::trusted::{ActorPhase, SlotActorCatalog, owns_write};
use super::super::banked_lifo::{BankedLifo, StorageError};
use bits::low_bits;
pub(super) use credits::Awaiting;
pub use credits::CreditCall;
#[cfg(verus_keep_ghost)]
pub(super) use credits::CreditIssuer;
#[cfg(verus_keep_ghost)]
pub(super) use credits::CreditReading;
pub use credits::CreditReceipt;
#[cfg(verus_keep_ghost)]
pub use credits::CreditRequest;
use credits::Credits;
pub(super) use credits::LinkDirectory;
#[cfg(verus_keep_ghost)]
pub(super) use credits::LinkOwner;
#[cfg(verus_keep_ghost)]
use credits::physical_word::CurrentWord;
use credits::physical_word::PhysicalWord;
#[cfg(verus_keep_ghost)]
pub(super) use credits::physical_word::{SlotActors, SlotLease};
pub(super) use credits::physical_word::{SlotCheckout, SlotPublication};
#[cfg(verus_keep_ghost)]
pub(super) use credits::traffic;
#[cfg(verus_keep_ghost)]
pub(super) use credits::values;
#[cfg(verus_keep_ghost)]
use credits::{
    AvailabilityState, bit_of, initial_bitmap, initial_bitmap_valid, is_free,
    reserved_has_free_bit, word_of, word_value,
};
use credits::{Seen, SlotState, SlotView};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use values::{SlotCustody, extract_slots, pending_slots};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

mod bits;
mod credits;
mod storage;

verus! {

const WORD_SHIFT: u32 = 6;
const WORD_MASK: u32 = 63;

broadcast use group_view_history;

pub(super) struct AvailableSlots {
    credits: Credits,
    words: Vec<PhysicalWord>,
    #[allow(dead_code, reason = "the layout is used only in proofs")]
    value_locations: Ghost<Seq<CellId>>,
    #[allow(dead_code, reason = "the link directory is used only in proofs")]
    link_directory: Ghost<LinkDirectory>,
    #[allow(dead_code, reason = "the actor catalog identity is used only in proofs")]
    slot_actor_id: Ghost<InstanceId>,
}

#[allow(dead_code, reason = "the return receipt is used only in proofs")]
pub tracked struct SlotReturn {
    pub tracked receipt: CreditReceipt,
    pub tracked publication: SlotPublication,
}

#[allow(dead_code, reason = "admission evidence is used only in proofs")]
pub tracked struct PushAdmission {
    pub tracked invalid: Option<CreditCall>,
    pub tracked receipt: Option<CreditReceipt>,
    pub tracked pending: Option<Awaiting>,
    pub tracked checkout: Option<SlotCheckout>,
}

impl AvailableSlots {
    pub(super) proof fn respond(
        tracked &self, tracked issuer: &CreditIssuer, tracked pending: Awaiting,
    ) -> (tracked observed: CreditReading)
        requires
            issuer.instance_id() == self.identity(), pending.instance_id() == self.identity(),
        ensures
            observed.instance_id() == self.identity(),
            observed.element().accounted() && observed.element().responses > 0,
            observed.element().admissions.contains(pending.element()),
            observed.element().admissions.len() <= issuer.value(),
    {
        self.credits.respond(issuer, pending)
    }

    pub(super) proof fn while_awaiting(
        tracked &self, tracked issuer: &CreditIssuer, tracked pending: &Awaiting, tracked prior: &CreditReading,
    ) -> (counts: (nat, nat, nat))
        requires
            issuer.instance_id() == self.identity(), pending.instance_id() == self.identity(),
            prior.instance_id() == self.identity(),
        ensures
            counts.0 == counts.1 + counts.2,
            counts.0 <= issuer.value(), counts.1 > 0, counts.2 >= prior.element().responses,
    {
        self.credits.while_awaiting(issuer, pending, prior)
    }

    pub(super) proof fn admission_counts(
        tracked &self, tracked issuer: &CreditIssuer, tracked event: &CreditReceipt,
    ) -> (counts: (nat, nat, nat, nat))
        requires
            issuer.instance_id() == self.identity(), event.instance_id() == self.identity(),
            event.element().2.returned_slot.is_none(),
        ensures ({
            let (first, credits, admissions, edits) = counts;
            &&& first < event.element().1 <= first + credits
            &&& 1 <= admissions <= issuer.value()
            &&& credits <= issuer.value()
            &&& credits <= 2 * admissions
            &&& edits <= 2 * admissions
        }),
    {
        self.credits.admission_counts(issuer, event)
    }

    pub(super) proof fn refusal_bound(tracked &self, tracked issuer: &CreditIssuer, tracked event: &CreditReceipt)
        requires issuer.instance_id() == self.identity(), event.instance_id() == self.identity(),
            event.element().2.full(),
        ensures self.slots() < issuer.value(),
    {
        self.credits.refusal_bound(issuer, event);
    }

    pub(super) proof fn unspent_refusal_bound(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            event.element().2.full(),
        ensures self.slots() + 1 < issuer.value(),
    {
        self.credits.unspent_refusal_bound(issuer, event, unspent);
    }

    pub(super) proof fn return_recorded(
        tracked &self,
        tracked returned: &CreditReceipt,
        tracked event: &CreditReceipt,
    )
        requires
            returned.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            returned.element().2.returned_slot.is_some(),
            returned.element().1 < event.element().1,
        ensures
            event.element().2.completed_returns.contains(returned.element().1),
    {
        self.credits.return_recorded(returned, event);
    }

    pub(super) proof fn distinct_return_timestamps(
        tracked &self,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
    )
        requires
            first.instance_id() == self.identity(),
            second.instance_id() == self.identity(),
            first.element().0 != second.element().0,
        ensures
            first.element().1 != second.element().1,
    {
        self.credits.distinct_return_timestamps(first, second);
    }

    pub(super) proof fn recycled_refusal_bound(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        stamps: Set<nat>,
    )
        requires
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.slots() + 2 * event.element().2.completed_returns.len() < issuer.value(),
            self.slots() + 2 * stamps.len() < issuer.value(),
    {
        self.credits.recycled_refusal_bound(issuer, event, stamps);
    }

    pub(super) proof fn unspent_recycled_refusal_bound(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked event: &CreditReceipt,
        tracked unspent: &CreditCall,
        stamps: Set<nat>,
    )
        requires
            issuer.instance_id() == self.identity(),
            event.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            event.element().2.full(),
            stamps.subset_of(event.element().2.completed_returns),
        ensures
            self.slots() + 2 * event.element().2.completed_returns.len() + 1 < issuer.value(),
            self.slots() + 2 * stamps.len() + 1 < issuer.value(),
    {
        self.credits.unspent_recycled_refusal_bound(issuer, event, unspent, stamps);
    }

    pub(super) proof fn distinct_grants(
        tracked &self, tracked issuer: &CreditIssuer, tracked first: &CreditReceipt, tracked second: &CreditReceipt,
    )
        requires
            issuer.instance_id() == self.identity(),
            first.instance_id() == self.identity(), second.instance_id() == self.identity(),
            first.element().2.granted(), second.element().2.granted(), first.element().0 != second.element().0,
        ensures 4 <= self.slots() + issuer.value(),
    {
        self.credits.distinct_grants(issuer, first, second);
    }

    pub(super) proof fn unspent_distinct_grants(
        tracked &self,
        tracked issuer: &CreditIssuer,
        tracked first: &CreditReceipt,
        tracked second: &CreditReceipt,
        tracked unspent: &CreditCall,
    )
        requires
            issuer.instance_id() == self.identity(),
            first.instance_id() == self.identity(),
            second.instance_id() == self.identity(),
            unspent.instance_id() == self.identity(),
            first.element().2.granted(),
            second.element().2.granted(),
            first.element().0 != second.element().0,
        ensures 5 <= self.slots() + issuer.value(),
    {
        self.credits.unspent_distinct_grants(issuer, first, second, unspent);
    }

    pub proof fn issue(
        tracked &self,
        tracked issuer: &mut CreditIssuer,
        request: CreditRequest,
        bitmap_ns: int,
    ) -> (tracked call: CreditCall)
        requires self.wf(bitmap_ns), old(issuer).instance_id() == self.identity(),
        ensures
            final(issuer).instance_id() == self.identity(),
            final(issuer).value() == old(issuer).value() + 1,
            call.instance_id() == self.identity(),
            call.key() == old(issuer).value(),
            call.value() == request,
    {
        self.credits.issue(issuer, request)
    }

    pub proof fn acquire_covers_return(
        tracked &self,
        tracked lease: &SlotLease,
        tracked publication: &SlotPublication,
        bitmap_ns: int,
    )
        requires
            self.wf(bitmap_ns),
            lease.instance_id() == self.identity(),
            publication.instance_id() == self.identity(),
            lease.element() == publication.element().0,
            lease.valid_publication(),
        ensures
            lease.released_at() >= publication.element().1.0,
            lease.released_view().contains(publication.element().1.1),
    {
        self.credits.acquire_covers_return(lease, publication);
    }

    pub closed spec fn credit_ns(&self) -> int {
        self.credits.namespace()
    }

    pub closed spec fn identity(&self) -> vstd::tokens::InstanceId {
        self.credits.identity()
    }

    pub closed spec fn slots(&self) -> nat {
        self.credits.slots()
    }

    pub closed spec fn credit_seen(&self, view: ThreadView, at: nat) -> bool {
        self.credits.seen(view, at)
    }

    pub proof fn carry_credit_seen(&self, earlier: ThreadView, later: ThreadView, at: nat)
        requires
            self.credit_seen(earlier, at),
            later.contains(earlier),
        ensures
            self.credit_seen(later, at),
    {
        self.credits.carry_seen(earlier, later, at);
    }

    pub(super) closed spec fn layout_fits(capacity: u32) -> bool {
        ((capacity as nat + 63) / 64) * size_of::<PhysicalWord>() as nat <= isize::MAX
    }

    pub closed spec fn value_locations(&self) -> Seq<CellId> {
        self.value_locations@
    }

    pub closed spec fn link_directory(&self) -> LinkDirectory {
        self.link_directory@
    }

    pub closed spec fn slot_actor_id(&self) -> InstanceId {
        self.slot_actor_id@
    }

    pub(super) open spec fn owns_checkout(&self, idx: u32, checkout: SlotCheckout, view: ThreadView) -> bool {
        let lease = checkout.lease;
        &&& idx < self.slots()
        &&& lease.element() == idx
        &&& lease.instance_id() == self.identity()
        &&& lease.valid_publication()
        &&& lease.value_owner().valid(self.value_locations()[idx as int])
        &&& lease.value_owner().seen(view)
        &&& view.contains(lease.released_view())
        &&& owns_write(self.link_directory(), idx as nat, checkout.link, view)
        &&& checkout.link.payload.is_none()
        &&& checkout.actors.matches(self.slot_actor_id(), ActorPhase::Outside(idx))
    }

    pub closed spec fn wf(&self, bitmap_ns: int) -> bool {
        &&& self.credits.wf()
        &&& 0 < self.slots() <= u32::MAX
        &&& self.value_locations().len() == self.slots()
        &&& self.words@.len() == (self.slots() + 63) / 64
        &&& forall|word: int| 0 <= word < self.words@.len()
            ==> word_layout(#[trigger] self.words@[word], self.credits, word, bitmap_ns, self.value_locations(), self.link_directory(), self.slot_actor_id())
    }
}

spec fn word_layout(word: PhysicalWord, credits: Credits, index: int, ns: int, locations: Seq<CellId>,
    directory: LinkDirectory, catalog: InstanceId,
) -> bool {
    &&& word.wf()
    &&& word.identity() == credits.identity()
    &&& word.slots() == credits.slots()
    &&& word.word_index() == index
    &&& word.namespace() == ns
    &&& word.value_locations() == locations
    &&& word.link_directory() == directory
    &&& word.slot_actor_id() == catalog
}

} // verus!

#[verus_verify]
impl AvailableSlots {
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut SlotView>, Ghost(bitmap_ns): Ghost<int>,
            Tracked(call): Tracked<CreditCall> -> witness: Tracked<PushAdmission>
        requires
            self.wf(bitmap_ns),
            call.instance_id() == self.identity(),
            call.value() == CreditRequest::Reserve,
        ensures
            final(vs)@.contains(old(vs)@),
            result is Err ==> result->Err_0 == value,
            result is Ok ==> class < CLASSES && result->Ok_0 < self.slots(),
            class >= CLASSES ==> {
                &&& result is Err
                &&& final(vs)@ == old(vs)@
                &&& witness@.invalid == Some(call)
                &&& witness@.pending is None
                &&& witness@.receipt is None
                &&& witness@.checkout is None
            },
            class < CLASSES && result is Err ==> {
                &&& witness@.invalid is None
                &&& witness@.checkout is None
                &&& witness@.receipt is Some
                &&& witness@.pending is Some
                &&& witness@.pending->Some_0.instance_id() == self.identity()
                &&& witness@.pending->Some_0.element() == witness@.receipt->Some_0.element()
                &&& witness@.receipt->Some_0.instance_id() == self.identity()
                &&& witness@.receipt->Some_0.element().0 == call.key()
                &&& witness@.receipt->Some_0.element().2.full()
                &&& forall|ts: nat| #[trigger] self.credit_seen(old(vs)@, ts)
                    ==> ts < witness@.receipt->Some_0.element().1
            },
            class < CLASSES && result is Ok ==> {
                &&& witness@.invalid is None
                &&& witness@.checkout is Some
                &&& self.owns_checkout(result->Ok_0, witness@.checkout->Some_0, final(vs)@)
                &&& witness@.receipt is Some
                &&& witness@.pending is Some
                &&& witness@.pending->Some_0.instance_id() == self.identity()
                &&& witness@.pending->Some_0.element() == witness@.receipt->Some_0.element()
                &&& witness@.receipt->Some_0.instance_id() == self.identity()
                &&& witness@.receipt->Some_0.element().0 == call.key()
                &&& witness@.receipt->Some_0.element().2.granted()
                &&& forall|ts: nat| #[trigger] self.credit_seen(old(vs)@, ts)
                    ==> ts < witness@.receipt->Some_0.element().1
            },
    )]
    #[inline]
    pub(super) fn acquire_for_class<const CLASSES: usize>(
        &self,
        class: usize,
        value: u64,
    ) -> Result<u32, u64> {
        proof_decl! { let tracked witness; }
        let result = if class >= CLASSES {
            proof! {
                witness = PushAdmission {
                    invalid: Some(call),
                    pending: None,
                    receipt: None,
                    checkout: None,
                };
            }
            Err(value)
        } else {
            let (acquired, _admission) = verus_exec_expr! {
                self.acquire_with_tokens(Tracked(vs), Ghost(bitmap_ns), Tracked(call))
            };
            proof_decl! {
                let tracked (checkout, receipt, due) = _admission.get();
                witness = PushAdmission {
                    invalid: None,
                    receipt: Some(receipt),
                    pending: Some(due),
                    checkout,
                };
            }
            if let Some(idx) = acquired {
                Ok(idx)
            } else {
                Err(value)
            }
        };
        proof_with! { |= Tracked(witness) }
        result
    }

    #[verus_spec(result =>
        requires capacity != 0,
        ensures result.is_ok() == Self::layout_fits(capacity),
    )]
    pub(super) fn check_layout(capacity: u32) -> Result<(), StorageError> {
        let words = (capacity - 1) / 64 + 1;
        if BankedLifo::array_fits::<PhysicalWord>(words as usize) {
            Ok(())
        } else {
            Err(StorageError)
        }
    }

    #[verus_spec(result => requires capacity != 0, ensures result.is_ok() ==> result->Ok_0@.len() == 0)]
    pub(super) fn reserve_words(capacity: u32) -> Result<Vec<PhysicalWord>, StorageError> {
        let mut words = Vec::new();
        words
            .try_reserve_exact(((capacity - 1) / 64 + 1) as usize)
            .map_err(|_| StorageError)?;
        Ok(words)
    }

    #[verus_spec(result =>
        with Ghost(credit_ns): Ghost<int>, Ghost(bitmap_ns): Ghost<int>,
            Ghost(locations): Ghost<Seq<CellId>>, Ghost(directory): Ghost<LinkDirectory>,
            Tracked(owners): Tracked<Map<nat, SlotCustody>>, Tracked(catalog): Tracked<&SlotActorCatalog>,
            Tracked(view): Tracked<ViewSeen> -> issuer: Tracked<CreditIssuer>
        requires capacity != 0, words@.len() == 0, locations.len() == capacity,
            catalog.capacity() == capacity,
            pending_slots(locations, directory, catalog.id(), owners, 0, view@),
        ensures result.wf(bitmap_ns), result.slots() == capacity as nat,
            result.value_locations() == locations,
            result.link_directory() == directory, result.slot_actor_id() == catalog.id(),
            result.credit_ns() == credit_ns, issuer@.instance_id() == result.identity(),
            issuer@.value() == 0,
    )]
    pub(super) fn initialize(capacity: u32, mut words: Vec<PhysicalWord>) -> Self {
        let word_count = (capacity - 1) / 64 + 1;
        let tail_bits = capacity & WORD_MASK;
        proof_decl! {
            let ghost layout = initial_bitmap(capacity as nat);
            let tracked mut owners = owners;
        }
        proof! {
            initial_bitmap_valid(capacity as nat);
            assert(word_count as nat == (capacity as nat + 63) / 64);
            assert(tail_bits == capacity % 64u32) by (bit_vector)
                requires tail_bits == capacity & 63u32;
        }
        let (credits, _state) =
            verus_exec_expr! { Credits::new(capacity, Ghost(credit_ns), Ghost(layout)) };
        proof_decl! {
            let tracked (instance, mut tokens, mut stamps, issuer) = _state.get();
        }
        let mut index = 0u32;
        verus_exec_expr! {
        while index < word_count
            invariant
                credits.wf(),
                layout == initial_bitmap(capacity as nat),
                credits::initial_words(layout, capacity as nat),
                credits.slots() == capacity,
                credits.namespace() == credit_ns,
                instance.id() == credits.identity(),
                instance.capacity() == capacity,
                tokens.instance_id() == credits.identity(),
                stamps.instance_id() == credits.identity(),
                forall|at: nat| index <= at < word_count
                    ==> #[trigger] stamps.dom().contains(at),
                forall|at: nat| index <= at < word_count
                    ==> #[trigger] stamps[at] == Map::empty(),
                index <= word_count,
                words@.len() == index,
                word_count as nat == (capacity as nat + 63) / 64,
                capacity > 0,
                locations.len() == capacity,
                catalog.capacity() == capacity,
                pending_slots(locations, directory, catalog.id(), owners, index as nat, view@),
                tail_bits == capacity % 64u32,
                forall|old: int| 0 <= old < index
                    ==> word_layout(#[trigger] words@[old], credits, old, bitmap_ns, locations, directory, catalog.id()),
                forall|at: nat| index <= at < word_count
                    ==> #[trigger] tokens.dom().contains(at),
                forall|at: nat| 0 <= at < word_count
                    ==> #[trigger] layout.dom().contains(at),
                forall|at: nat| index <= at < word_count
                    ==> #[trigger] tokens[at] == (layout[at], 0nat),
            decreases word_count - index,
        {
            let value = if index + 1 == word_count && tail_bits != 0 {
                low_bits(tail_bits)
            } else {
                u64::MAX
            };
            assert(tokens.dom().contains(index as nat));
            assert(tokens[index as nat] == (layout[index as nat], 0nat));
            assert(layout[index as nat] == word_value(capacity as nat, index as nat));
            let tracked word_token = tokens.remove(index as nat);
            let tracked returns = stamps.remove(index as nat);
            assert(value == word_value(capacity as nat, index as nat));
            assert forall|idx: nat| word_of(idx) == index implies
                #[trigger] is_free(value, bit_of(idx)) == (idx < capacity) by {
                assert(idx == word_of(idx) * 64 + bit_of(idx));
                if idx < capacity {
                    assert(is_free(layout[word_of(idx)], bit_of(idx)));
                } else {
                    assert(!is_free(layout[index as nat], bit_of(idx)));
                }
            }
            let tracked free = extract_slots(locations, directory, catalog.id(), &mut owners, index as nat, view@);
            let word = PhysicalWord::new(
                value, Ghost(bitmap_ns), Tracked(instance.clone()), Tracked(word_token), Tracked(returns),
                Ghost((locations, directory)), Tracked((free, view, catalog.clone())),
            );
            words.push(word);
            index += 1;
        }
        }
        let slots = verus_exec_expr! {
            Self { credits, words, value_locations: Ghost(locations), link_directory: Ghost(directory),
                slot_actor_id: Ghost(catalog.id()) }
        };
        proof_with! { |= Tracked(issuer) }
        slots
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut SlotView>, Ghost(bitmap_ns): Ghost<int>,
            Tracked(slot): Tracked<SlotLease>, Tracked(link): Tracked<LinkOwner>,
            Tracked(actors): Tracked<SlotActors>, Tracked(call): Tracked<CreditCall>
            -> returned: Tracked<SlotReturn>
        requires
            self.wf(bitmap_ns),
            idx < self.slots(),
            slot.instance_id() == self.identity(),
            slot.element() == idx as nat,
            vs@.contains(slot.released_view()),
            slot.value_owner().valid(self.value_locations()[idx as int]),
            slot.value_owner().seen(vs@),
            owns_write(self.link_directory(), idx as nat, link, vs@),
            link.payload.is_none(),
            actors.matches(self.slot_actor_id(), ActorPhase::Returning(idx)),
            call.instance_id() == self.identity(),
            call.value() == CreditRequest::Return,
        ensures
            final(vs)@.contains(old(vs)@),
            returned@.receipt.instance_id() == self.identity(),
            returned@.receipt.element().0 == call.key(),
            returned@.receipt.element().2.returned_slot == Some(idx as nat),
            returned@.publication.instance_id() == self.identity(),
            returned@.publication.element().0 == idx,
            returned@.publication.element().1.1.contains(old(vs)@),
            self.credit_seen(final(vs)@, returned@.receipt.element().1),
        no_unwind
    )]
    #[cfg_attr(
        not(doc),
        allow(clippy::unused_unit, reason = "the proof returns a receipt")
    )]
    #[inline]
    pub(super) fn release(&self, idx: u32) {
        let index = (idx >> WORD_SHIFT) as usize;
        proof! {
            assert(idx >> 6 == idx / 64u32) by (bit_vector);
            assert(index as nat == word_of(idx as nat));
            assert(index < self.words@.len());
            assert(word_layout(self.words@[index as int], self.credits, index as int, bitmap_ns, self.value_locations(), self.link_directory(), self.slot_actor_id()));
        }
        let word = &self.words[index];
        let (_credit, _publication) = verus_exec_expr! {
            word.publish_return(idx, Tracked(vs), Tracked(SlotCheckout { lease: slot, link, actors }))
        };
        proof_decl! { let tracked credit = _credit.get(); }
        proof_decl! { let tracked receipt: CreditReceipt; }
        proof_with! { Tracked(vs), Tracked(credit), Ghost(idx as nat), Tracked(call) => Tracked(receipt) }
        self.credits.return_credit();
        proof_decl! {
            let tracked witness = SlotReturn { receipt, publication: _publication.get() };
        }
        proof_with! { |= Tracked(witness) }
        ()
    }
}

verus! {

type ClaimToken = Result<SlotCheckout, SlotState::reserved>;
type AdmissionTokens = (Option<SlotCheckout>, CreditReceipt, Awaiting);

spec fn inspected(miss: (CurrentWord, Seen<u64>), index: int, read_id: vstd::tokens::InstanceId) -> bool {
    &&& miss.0.index == index
    &&& miss.0.point.hist().is_max_timestamp(miss.0.time)
    &&& miss.0.point.hist().value(miss.0.time) == miss.0.bits
    &&& miss.1.belongs(miss.0.point.loc(), read_id)
    &&& miss.1.value() == 0
    &&& miss.1.time() >= miss.0.time
    &&& miss.0.bits != 0 ==> miss.1.time() > miss.0.time
}

spec fn sweep_matches(state: AvailabilityState, misses: Seq<(CurrentWord, Seen<u64>)>) -> bool {
    &&& misses.len() == (state.capacity + 63) / 64
    &&& forall|i: int| 0 <= i < misses.len()
        ==> (#[trigger] misses[i]).0.bits == state.words[i as nat].0
}

proof fn stable_sweep_has_a_free_word(
    state: AvailabilityState,
    misses: Seq<(CurrentWord, Seen<u64>)>,
    words: Seq<PhysicalWord>,
)
    requires
        sweep_matches(state, misses),
        state.partition(),
        state.valid_slots(),
        state.bits_are_ownership(),
        state.reserved != 0,
        words.len() == misses.len(),
        forall|i: int| 0 <= i < misses.len() ==> inspected(#[trigger] misses[i], i, words[i].read_id()),
    ensures exists|i: int| 0 <= i < misses.len()
        && (#[trigger] misses[i]).1.time() > misses[i].0.time
        && misses[i].0.bits != 0 && misses[i].1.value() == 0,
{
    reserved_has_free_bit(state);
    let slot = choose|idx: nat| idx < state.capacity
        && is_free(#[trigger] state.words[word_of(idx)].0, (idx % 64) as u64);
    let word = word_of(slot) as int;
    assert(0 <= word < misses.len());
    let bits = misses[word].0.bits;
    assert(bits == state.words[word_of(slot)].0);
    let bit = (slot % 64) as u64;
    assert((bits >> bit) & 1 == 1);
    assert(bits != 0) by (bit_vector)
        requires (bits >> bit) & 1 == 1;
    assert(inspected(misses[word], word, words[word].read_id()));
}

impl AvailableSlots {
    #[inline]
    fn acquire_with_tokens(
        &self,
        Tracked(vs): Tracked<&mut SlotView>,
        Ghost(ns): Ghost<int>,
        Tracked(call): Tracked<CreditCall>,
    ) -> (out: (Option<u32>, Tracked<AdmissionTokens>))
        requires
            self.wf(ns),
            call.instance_id() == self.identity(),
            call.value() == CreditRequest::Reserve,
        ensures
            final(vs)@.contains(old(vs)@),
            out.0 is Some <==> out.1@.0 is Some,
            out.0 is Some ==> self.owns_checkout(out.0->0, out.1@.0->0, final(vs)@),
            out.1@.1.instance_id() == self.identity(),
            out.1@.1.element().0 == call.key(),
            out.1@.2.instance_id() == self.identity(),
            out.1@.2.element() == out.1@.1.element(),
            out.0 is None <==> out.1@.1.element().2.full(),
            out.0 is Some ==> out.1@.1.element().2.granted(),
            forall|ts: nat| #[trigger] self.credit_seen(old(vs)@, ts) ==> ts < out.1@.1.element().1,
    {
        let (available, Tracked(reservation), Tracked(decision)) =
            self.credits.reserve_with_progress(Tracked(vs), Tracked(call));
        let tracked (receipt, due) = decision;
        if available == 0 {
            return (None, Tracked((None, receipt, due)));
        }
        let tracked reserved = reservation.tracked_unwrap();
        let (first, Tracked(token)) = self.attempt_word(0, Tracked(vs), Tracked(reserved), Ghost(ns));
        if let Some(idx) = first {
            return (Some(idx), Tracked((Some(token.tracked_unwrap()), receipt, due)));
        }
        let (idx, Tracked(owned)) =
            self.scan_reserved(available, Tracked(vs), Tracked(token.tracked_unwrap_err()), Ghost(ns));
        (Some(idx), Tracked((Some(owned), receipt, due)))
    }

    #[inline]
    fn attempt_word(
        &self,
        index: usize,
        Tracked(vs): Tracked<&mut SlotView>,
        Tracked(reserved): Tracked<SlotState::reserved>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (Option<u32>, Tracked<ClaimToken>))
        requires
            self.wf(ns),
            index < self.words@.len(),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0 is Some ==> out.1@ is Ok
                && self.owns_checkout(out.0->0, out.1@->Ok_0, final(vs)@),
            out.0 is None ==> out.1@ == Err(reserved),
    {
        let word = &self.words[index];
        let (bits, Tracked(seen)) = word.read_with_view(Tracked(vs));
        let (claim, token, _) = self.claim_from_word(
            index, bits, Tracked(vs), Tracked(reserved), Tracked(seen), Ghost(ns),
        );
        (claim, token)
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    fn claim_from_word(
        &self,
        index: usize,
        bits: u64,
        Tracked(vs): Tracked<&mut SlotView>,
        Tracked(reserved): Tracked<SlotState::reserved>,
        Tracked(initial): Tracked<Seen<u64>>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (Option<u32>, Tracked<ClaimToken>, Tracked<Option<Seen<u64>>>))
        requires
            self.wf(ns),
            index < self.words@.len(),
            self.words@[index as int].knows(initial, bits, vs@),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0 is Some ==> out.1@ is Ok
                && self.owns_checkout(out.0->0, out.1@->Ok_0, final(vs)@),
            out.0 is None ==> out.1@ == Err(reserved)
                && out.2@ is Some
                && self.words@[index as int].knows(out.2@->0, 0, final(vs)@)
                && out.2@->0.time() >= initial.time()
                && out.2@->0.follows(initial)
                && (bits != 0 ==> out.2@->0.count() > initial.count())
                && (bits != 0 ==> out.2@->0.time() > initial.time()),
    {
        let word = &self.words[index];
        let ghost initial_view = vs@;
        let tracked mut held = reserved;
        let tracked mut seen = initial;
        let ghost mut losses = 0nat;
        let mut current = bits;
        loop
            invariant
                self.wf(ns),
                index < self.words@.len(),
                *word == self.words@[index as int],
                held.count() == 1,
                held.instance_id() == self.identity(),
                held == reserved,
                initial_view == old(vs)@,
                vs@.contains(initial_view),
                word.knows(seen, current, vs@),
                seen.time() >= initial.time(),
                seen.follows(initial),
                initial.count() + losses <= seen.count(),
                bits != 0 && current == 0 ==> losses > 0,
                bits != 0 && current == 0 ==> seen.time() > initial.time(),
        {
            if current == 0 {
                return (None, Tracked(Err(held)), Tracked(Some(seen)));
            }
            let ghost prior_view = vs@;
            let (claim, Tracked(token), Tracked(failure)) =
                word.try_claim_with_tokens(current, Tracked(vs), Tracked(held), Tracked(seen));
            proof { ThreadView::contains_trans(vs@, prior_view, initial_view); }
            match claim {
                Ok(bit) => {
                    assert(token->Ok_0.lease.element() == index * 64 + bit);
                    assert(index * 64 + bit < self.slots());
                    assert(index * 64 + bit <= u32::MAX);
                    assert(index <= u32::MAX);
                    let idx = index as u32 * 64 + bit;
                    return (Some(idx), Tracked(token), Tracked(None));
                }
                Err(actual) => {
                    current = actual;
                    proof {
                        held = token.tracked_unwrap_err();
                        let before = seen;
                        seen = failure.tracked_unwrap();
                        losses = losses + 1;
                        assert(seen.follows(before));
                        assert(seen.follows(initial));
                        assert(losses <= 2 * seen.measured().admissions.len());
                        credits::traffic::pending(seen.sample().unwrap(), losses);
                    }
                }
            }
        }
    }

    #[cold]
    fn scan_reserved(
        &self,
        available: u32,
        Tracked(vs): Tracked<&mut SlotView>,
        Tracked(reserved): Tracked<SlotState::reserved>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (u32, Tracked<SlotCheckout>))
        requires
            self.wf(ns),
            0 < available <= self.slots(),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.owns_checkout(out.0, out.1@, final(vs)@),
    {
        let words_for_credits = ((available - 1) / 64 + 1) as usize;
        let hint = self.words.len() - words_for_credits;
        let start = if hint == 0 { 1 } else { hint };
        let (higher, Tracked(token)) =
            self.scan_range(start, self.words.len(), Tracked(vs), Tracked(reserved), Ghost(ns));
        if let Some(idx) = higher {
            return (idx, Tracked(token.tracked_unwrap()));
        }
        let (lower, Tracked(token)) =
            self.scan_range(1, start, Tracked(vs), Tracked(token.tracked_unwrap_err()), Ghost(ns));
        if let Some(idx) = lower {
            return (idx, Tracked(token.tracked_unwrap()));
        }
        self.scan_after_miss(Tracked(vs), Tracked(token.tracked_unwrap_err()), Ghost(ns))
    }

    fn scan_range(
        &self,
        start: usize,
        end: usize,
        Tracked(vs): Tracked<&mut SlotView>,
        Tracked(reserved): Tracked<SlotState::reserved>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (Option<u32>, Tracked<ClaimToken>))
        requires
            self.wf(ns),
            start <= end <= self.words@.len(),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0 is Some ==> out.1@ is Ok
                && self.owns_checkout(out.0->0, out.1@->Ok_0, final(vs)@),
            out.0 is None ==> out.1@ == Err(reserved),
    {
        let ghost initial_view = vs@;
        let tracked mut held = reserved;
        let mut index = start;
        while index < end
            invariant
                self.wf(ns),
                index <= end <= self.words@.len(),
                held == reserved,
                held.count() == 1,
                held.instance_id() == self.identity(),
                initial_view == old(vs)@,
                vs@.contains(initial_view),
            decreases end - index,
        {
            let ghost prior_view = vs@;
            let (claim, Tracked(token)) = self.attempt_word(index, Tracked(vs), Tracked(held), Ghost(ns));
            proof { ThreadView::contains_trans(vs@, prior_view, initial_view); }
            if claim.is_some() {
                assert(vs@.contains(old(vs)@));
                return (claim, Tracked(token));
            }
            proof { held = token.tracked_unwrap_err(); }
            index += 1;
        }
        (None, Tracked(Err(held)))
    }

    #[cold]
    #[verifier::exec_allows_no_decreases_clause]
    fn scan_after_miss(
        &self,
        Tracked(vs): Tracked<&mut SlotView>,
        Tracked(reserved): Tracked<SlotState::reserved>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (u32, Tracked<SlotCheckout>))
        requires
            self.wf(ns),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.owns_checkout(out.0, out.1@, final(vs)@),
    {
        let ghost initial_view = vs@;
        let tracked mut held = reserved;
        let tracked mut latest: Option<SlotState::snapshots> = None;
        let ghost mut sweeps = 0nat;
        // The reservation ensures that a sweep can find a bit if no other operation changes it.
        loop
            invariant
                self.wf(ns),
                latest.is_none() ==> sweeps == 0,
                latest.is_some() ==> latest.unwrap().instance_id() == self.identity()
                    && sweeps <= latest.unwrap().element().edits,
                held == reserved,
                held.count() == 1,
                held.instance_id() == self.identity(),
                initial_view == old(vs)@,
                vs@.contains(initial_view),
        {
            let mut index = 0usize;
            let ghost prior_end = if latest.is_none() { 0nat } else { latest.unwrap().element().edits };
            let ghost mut opened = 0nat;
            let ghost mut misses: Seq<(CurrentWord, Seen<u64>)> = Seq::empty();
            while index < self.words.len()
                invariant
                    self.wf(ns),
                    index <= self.words@.len(),
                    sweeps <= prior_end,
                    latest.is_none() ==> prior_end == 0 && index == 0,
                    index > 0 ==> prior_end <= opened <= latest.unwrap().element().edits,
                    latest.is_some() ==> latest.unwrap().instance_id() == self.identity()
                        && prior_end <= latest.unwrap().element().edits,
                    index > 0 ==> latest.unwrap().element().active(self.slots()),
                    index > 0 && latest.unwrap().element().edits == opened ==>
                        forall|i: nat| i < index ==> (#[trigger] latest.unwrap().element().words[i]).0 == 0,
                    misses.len() == index,
                    forall|i: int| 0 <= i < misses.len() ==>
                        inspected(#[trigger] misses[i], i, self.words@[i].read_id()),
                    held == reserved,
                    held.count() == 1,
                    held.instance_id() == self.identity(),
                    initial_view == old(vs)@,
                    vs@.contains(initial_view),
                decreases self.words@.len() - index,
            {
                let ghost prior_view = vs@;
                let word = &self.words[index];
                let tracked earlier = if latest.is_some() { Some(latest.tracked_borrow()) } else { None };
                let (bits, Tracked(seen), Ghost(sample)) =
                    word.sample_with_tokens(Tracked(vs), Tracked(&held), Tracked(earlier));
                let ghost start = seen;
                proof {
                    if index == 0 {
                        opened = start.measured().edits;
                    }
                    assert(prior_end <= opened <= start.measured().edits);
                    ThreadView::contains_trans(vs@, prior_view, initial_view);
                }
                let ghost prior_view = vs@;
                let (claim, Tracked(token), Tracked(zero)) = self.claim_from_word(
                    index, bits, Tracked(vs), Tracked(held), Tracked(seen), Ghost(ns),
                );
                proof { ThreadView::contains_trans(vs@, prior_view, initial_view); }
                if let Some(idx) = claim {
                    assert(vs@.contains(old(vs)@));
                    return (idx, Tracked(token.tracked_unwrap()));
                }
                proof {
                    held = token.tracked_unwrap_err();
                    let tracked observed = zero.tracked_unwrap();
                    observed.binds_word(word.location(), word.read_id(), vs@);
                    let now = observed.measured();
                    assert(start.measured().edits <= now.edits);
                    assert(opened <= start.measured().edits);
                    if now.edits == opened {
                        assert(now.words == start.measured().words);
                        assert(observed.count() <= now.words[index as nat].1);
                        assert(bits == 0);
                        assert forall|i: nat| i <= index implies (#[trigger] now.words[i]).0 == 0 by {
                            if i < index {
                                assert(latest.unwrap().element().words == now.words);
                                assert(latest.unwrap().element().words[i].0 == 0);
                            }
                        }
                    }
                    latest = observed.finish();
                    misses = misses.push((sample, observed));
                    assert(inspected(misses[index as int], index as int, word.read_id()));
                }
                index += 1;
            }
            proof {
                assert(misses.len() == self.words@.len());
                let now = latest.unwrap().element();
                assert(now.active(self.slots()));
                if now.edits == opened {
                    let slot = choose|idx: nat| idx < self.slots()
                        && is_free((#[trigger] now.words[word_of(idx)]).0, bit_of(idx));
                    assert(word_of(slot) < index);
                    assert(now.words[word_of(slot)].0 == 0);
                    let bit = bit_of(slot);
                    assert(((0u64 >> bit) & 1) == 1);
                    assert(((0u64 >> bit) & 1) != 1) by (bit_vector);
                    assert(false);
                }
                assert(prior_end <= opened < now.edits);
                sweeps = sweeps + 1;
                assert(sweeps <= 2 * now.admissions.len());
                credits::traffic::pending(latest.unwrap(), sweeps);
                assert forall|state: AvailabilityState|
                    #[trigger] sweep_matches(state, misses) && state.capacity == self.slots()
                        && state.partition() && state.valid_slots() && state.bits_are_ownership()
                        && state.reserved != 0
                    implies exists|i: int| 0 <= i < misses.len()
                        && (#[trigger] misses[i]).1.time() > misses[i].0.time
                        && misses[i].0.bits != 0 && misses[i].1.value() == 0 by {
                    stable_sweep_has_a_free_word(state, misses, self.words@);
                }
            }
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../../tests/unit/pool/size_class_pool/available_slots.rs"]
mod tests;
