// verus: proven
//! Exact admission and lock-free checkout of reusable slots.

use bits::low_bits;
use credits::Credits;
use credits::physical_word::PhysicalWord;
use credits::{SlotState, SlotView};
#[cfg(verus_keep_ghost)]
use credits::{initial_bitmap, initial_bitmap_valid, word_of, word_value};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

mod bits;
mod credits;

verus! {

const WORD_SHIFT: u32 = 6;
const WORD_MASK: u32 = 63;

broadcast use group_view_history;

pub(super) struct AvailableSlots {
    credits: Credits,
    words: Vec<PhysicalWord>,
}

impl AvailableSlots {
    pub closed spec fn credit_ns(&self) -> int {
        self.credits.namespace()
    }

    pub closed spec fn identity(&self) -> vstd::tokens::InstanceId {
        self.credits.identity()
    }

    pub closed spec fn slots(&self) -> nat {
        self.credits.slots()
    }

    pub closed spec fn wf(&self, bitmap_ns: int) -> bool {
        &&& self.credits.wf()
        &&& 0 < self.slots() <= u32::MAX
        &&& self.words@.len() == (self.slots() + 63) / 64
        &&& forall|word: int| 0 <= word < self.words@.len()
            ==> word_layout(#[trigger] self.words@[word], self.credits, word, bitmap_ns)
    }
}

spec fn word_layout(word: PhysicalWord, credits: Credits, index: int, ns: int) -> bool {
    &&& word.wf()
    &&& word.identity() == credits.identity()
    &&& word.slots() == credits.slots()
    &&& word.word_index() == index
    &&& word.namespace() == ns
}

} // verus!

#[verus_verify]
impl AvailableSlots {
    #[verus_spec(result =>
        with Ghost(credit_ns): Ghost<int>, Ghost(bitmap_ns): Ghost<int>
        requires capacity != 0,
        ensures result.wf(bitmap_ns), result.slots() == capacity as nat,
            result.credit_ns() == credit_ns,
    )]
    pub(super) fn new(capacity: u32) -> Self {
        let word_count = (capacity - 1) / 64 + 1;
        let tail_bits = capacity & WORD_MASK;
        proof_decl! {
            let ghost layout = initial_bitmap(capacity as nat);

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
            let tracked (instance, mut tokens) = _state.get();
        }
        let mut words = Vec::with_capacity(word_count as usize);
        let mut index = 0u32;
        verus_exec_expr! {
        while index < word_count
            invariant
                credits.wf(),
                layout == initial_bitmap(capacity as nat),
                credits.slots() == capacity,
                credits.namespace() == credit_ns,
                instance.id() == credits.identity(),
                instance.capacity() == capacity,
                tokens.instance_id() == credits.identity(),
                index <= word_count,
                words@.len() == index,
                word_count as nat == (capacity as nat + 63) / 64,
                capacity > 0,
                tail_bits == capacity % 64u32,
                forall|old: int| 0 <= old < index
                    ==> word_layout(#[trigger] words@[old], credits, old, bitmap_ns),
                forall|at: nat| index <= at < word_count
                    ==> #[trigger] tokens.dom().contains(at),
                forall|at: nat| 0 <= at < word_count
                    ==> #[trigger] layout.dom().contains(at),
                forall|at: nat| index <= at < word_count
                    ==> #[trigger] tokens[at] == layout[at],
            decreases word_count - index,
        {
            let value = if index + 1 == word_count && tail_bits != 0 {
                low_bits(tail_bits)
            } else {
                u64::MAX
            };
            assert(tokens.dom().contains(index as nat));
            assert(tokens[index as nat] == layout[index as nat]);
            assert(layout[index as nat] == word_value(capacity as nat, index as nat));
            let tracked word_token = tokens.remove(index as nat);
            assert(value == word_value(capacity as nat, index as nat));
            let word = PhysicalWord::new(
                value, Ghost(bitmap_ns), Tracked(instance.clone()), Tracked(word_token),
            );
            words.push(word);
            index += 1;
        }
        }
        Self { credits, words }
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut SlotView>, Ghost(bitmap_ns): Ghost<int>,
            Tracked(slot): Tracked<SlotState::owned>
        requires
            self.wf(bitmap_ns),
            idx < self.slots(),
            slot.instance_id() == self.identity(),
            slot.element() == idx as nat,
        ensures final(vs)@.contains(old(vs)@),
        no_unwind
    )]
    #[inline]
    pub(super) fn release(&self, idx: u32) {
        let index = (idx >> WORD_SHIFT) as usize;
        proof! {
            assert(idx >> 6 == idx / 64u32) by (bit_vector);
            assert(index as nat == word_of(idx as nat));
            assert(index < self.words@.len());
            assert(word_layout(self.words@[index as int], self.credits, index as int, bitmap_ns));
        }
        let word = &self.words[index];
        proof_decl! { let tracked credit: SlotState::pending_credit; }
        proof_with! { Tracked(vs), Tracked(slot) => Tracked(credit) }
        word.publish_return(idx);
        proof_with! { Tracked(vs), Tracked(credit) }
        self.credits.return_credit();
    }
}

#[verus_verify]
impl AvailableSlots {
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut SlotView>, Ghost(bitmap_ns): Ghost<int>
            -> owned: Tracked<Option<SlotState::owned>>
        requires self.wf(bitmap_ns),
        ensures
            final(vs)@.contains(old(vs)@),
            result is Some <==> owned@ is Some,
            result is Some ==> owned@->0.instance_id() == self.identity()
                && owned@->0.element() == result->0
                && result->0 < self.slots(),
    )]
    #[inline]
    pub(super) fn acquire(&self) -> Option<u32> {
        let (result, _owned) = verus_exec_expr! {
            self.acquire_with_tokens(Tracked(vs), Ghost(bitmap_ns))
        };
        proof_with! { |= _owned }
        result
    }

    #[verus_spec(idx =>
        with Tracked(vs): Tracked<&mut SlotView>, Ghost(bitmap_ns): Ghost<int>,
            Tracked(reserved): Tracked<SlotState::reserved> -> owned: Tracked<SlotState::owned>
        requires
            self.wf(bitmap_ns),
            0 < available <= self.slots(),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            owned@.instance_id() == self.identity(),
            owned@.element() == idx,
            idx < self.slots(),
    )]
    #[allow(dead_code, reason = "the allocator test finishes a staged reservation")]
    fn claim_reserved(&self, available: u32) -> u32 {
        let (idx, _owned) = verus_exec_expr! {
            self.scan_reserved(available, Tracked(vs), Tracked(reserved), Ghost(bitmap_ns))
        };
        proof_with! { |= _owned }
        idx
    }
}

verus! {

type ClaimToken = Result<SlotState::owned, SlotState::reserved>;

impl AvailableSlots {
    #[inline]
    fn acquire_with_tokens(
        &self,
        Tracked(vs): Tracked<&mut SlotView>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (Option<u32>, Tracked<Option<SlotState::owned>>))
        requires self.wf(ns),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0 is Some <==> out.1@ is Some,
            out.0 is Some ==> out.1@->0.instance_id() == self.identity()
                && out.1@->0.element() == out.0->0
                && out.0->0 < self.slots(),
    {
        let (available, Tracked(reservation)) = self.credits.reserve_with_progress(Tracked(vs));
        if available == 0 {
            return (None, Tracked(None));
        }
        let tracked reserved = reservation.tracked_unwrap();
        let (first, Tracked(token)) = self.attempt_word(0, Tracked(vs), Tracked(reserved), Ghost(ns));
        if let Some(idx) = first {
            return (Some(idx), Tracked(Some(token.tracked_unwrap())));
        }
        let (idx, Tracked(owned)) =
            self.scan_reserved(available, Tracked(vs), Tracked(token.tracked_unwrap_err()), Ghost(ns));
        (Some(idx), Tracked(Some(owned)))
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
                && out.1@->Ok_0.instance_id() == self.identity()
                && out.1@->Ok_0.element() == out.0->0
                && out.0->0 < self.slots(),
            out.0 is None ==> out.1@ == Err(reserved),
    {
        let word = &self.words[index];
        let bits = word.read_with_view(Tracked(vs));
        self.claim_from_word(word, index, bits, Tracked(vs), Tracked(reserved), Ghost(ns))
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    fn claim_from_word(
        &self,
        word: &PhysicalWord,
        index: usize,
        mut bits: u64,
        Tracked(vs): Tracked<&mut SlotView>,
        Tracked(reserved): Tracked<SlotState::reserved>,
        Ghost(ns): Ghost<int>,
    ) -> (out: (Option<u32>, Tracked<ClaimToken>))
        requires
            self.wf(ns),
            index < self.words@.len(),
            *word == self.words@[index as int],
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0 is Some ==> out.1@ is Ok
                && out.1@->Ok_0.instance_id() == self.identity()
                && out.1@->Ok_0.element() == out.0->0
                && out.0->0 < self.slots(),
            out.0 is None ==> out.1@ == Err(reserved),
    {
        let ghost initial_view = vs@;
        let tracked mut held = reserved;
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
        {
            if bits == 0 {
                return (None, Tracked(Err(held)));
            }
            let ghost prior_view = vs@;
            let (claim, Tracked(token)) = word.try_claim_with_tokens(bits, Tracked(vs), Tracked(held));
            proof { ThreadView::contains_trans(vs@, prior_view, initial_view); }
            match claim {
                Ok(bit) => {
                    assert(token->Ok_0.element() == index * 64 + bit);
                    assert(index * 64 + bit < self.slots());
                    assert(index * 64 + bit <= u32::MAX);
                    assert(index <= u32::MAX);
                    let idx = index as u32 * 64 + bit;
                    return (Some(idx), Tracked(token));
                }
                Err(actual) => {
                    bits = actual;
                    proof { held = token.tracked_unwrap_err(); }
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
    ) -> (out: (u32, Tracked<SlotState::owned>))
        requires
            self.wf(ns),
            0 < available <= self.slots(),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            out.1@.instance_id() == self.identity(),
            out.1@.element() == out.0,
            out.0 < self.slots(),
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
                && out.1@->Ok_0.instance_id() == self.identity()
                && out.1@->Ok_0.element() == out.0->0
                && out.0->0 < self.slots(),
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
    ) -> (out: (u32, Tracked<SlotState::owned>))
        requires
            self.wf(ns),
            reserved.count() == 1,
            reserved.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            out.1@.instance_id() == self.identity(),
            out.1@.element() == out.0,
            out.0 < self.slots(),
    {
        let ghost initial_view = vs@;
        let tracked mut held = reserved;
        // The reservation ensures that a sweep can find a bit if no other operation changes it.
        loop
            invariant
                self.wf(ns),
                held == reserved,
                held.count() == 1,
                held.instance_id() == self.identity(),
                initial_view == old(vs)@,
                vs@.contains(initial_view),
        {
            let mut index = 0usize;
            while index < self.words.len()
                invariant
                    self.wf(ns),
                    index <= self.words@.len(),
                    held == reserved,
                    held.count() == 1,
                    held.instance_id() == self.identity(),
                    initial_view == old(vs)@,
                    vs@.contains(initial_view),
                decreases self.words@.len() - index,
            {
                let ghost prior_view = vs@;
                let word = &self.words[index];
                let bits = word.sample_with_tokens(Tracked(vs));
                proof { ThreadView::contains_trans(vs@, prior_view, initial_view); }
                let ghost prior_view = vs@;
                let (claim, Tracked(token)) =
                    self.claim_from_word(word, index, bits, Tracked(vs), Tracked(held), Ghost(ns));
                proof { ThreadView::contains_trans(vs@, prior_view, initial_view); }
                if let Some(idx) = claim {
                    assert(vs@.contains(old(vs)@));
                    return (idx, Tracked(token.tracked_unwrap()));
                }
                proof { held = token.tracked_unwrap_err(); }
                index += 1;
            }
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../../tests/unit/pool/size_class_pool/available_slots.rs"]
mod tests;
