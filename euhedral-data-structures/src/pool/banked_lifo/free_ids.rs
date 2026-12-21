// verus: proven
//! Reusable metadata IDs with a bounded prefix search.

#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, has_bit};
#[cfg(verus_keep_ghost)]
use super::trusted::{WordIds, axiom_u64_trailing_zeros};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;

mod word;

pub(super) use word::FreeWord;

verus! {

broadcast use group_thread_view_axioms;

#[derive(Debug)]
pub(in crate::pool) struct StorageError;

pub(super) struct FreeIds {
    words: Vec<FreeWord>,
    #[allow(dead_code, reason = "proofs bind the word directory to its allocated capacity")]
    capacity: Ghost<usize>,
    #[allow(dead_code, reason = "proofs record the shared bitmap invariant namespace")]
    ns: Ghost<int>,
}

pub(super) open spec fn ceil_words(capacity: nat) -> nat {
    let extra: nat = if capacity % 64 == 0 { 0 } else { 1 };
    (capacity / 64 + extra) as nat
}

spec fn prefix_mask(capacity: nat, word: nat) -> u64 {
    let remaining = capacity - 64 * word;
    let width = if remaining < 64 { remaining } else { 64 };
    u64::MAX >> ((64 - width) as u64)
}

impl FreeIds {
    pub(super) closed spec fn capacity(&self) -> usize { self.capacity@ }

    pub(super) closed spec fn namespace(&self) -> int { self.ns@ }

    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.words@.len() == ceil_words(self.capacity@ as nat)
        &&& valid_words(self.words@, self.capacity@, self.ns@)
    }

    pub(super) closed spec fn owns(&self, index: usize, token: IdLease) -> bool {
        let word = (index / 64) as int;
        &&& index < self.capacity()
        &&& 0 <= word < self.words@.len()
        &&& token.bit() == (index % 64) as u32
        &&& token.instance_id() == self.words@[word].identity()
    }

    pub(super) closed spec fn missed(
        &self, bound: usize, inspected: nat, checks: Map<nat, WordIds::samples>,
    ) -> bool {
        &&& checked_words(checks, inspected)
        &&& inspected <= ceil_words(bound as nat)
        &&& forall|index: nat| #[trigger] checks.dom().contains(index) ==> {
            let sample = checks[index];
            &&& index < self.words@.len()
            &&& sample.instance_id() == self.words@[index as int].identity()
            &&& sample.element().1 & prefix_mask(bound as nat, index) == 0
        }
    }
}

spec fn checked_words(checks: Map<nat, WordIds::samples>, inspected: nat) -> bool {
    forall|index: nat| #[trigger] checks.dom().contains(index) <==> index < inspected
}

spec fn valid_words(words: Seq<FreeWord>, capacity: usize, ns: int) -> bool {
    forall|index: int| 0 <= index < words.len() ==> {
        let word = #[trigger] words[index];
        &&& word.wf()
        &&& word.namespace() == ns
        &&& word.allowed() == prefix_mask(capacity as nat, index as nat)
    }
}

#[inline]
fn words_for(capacity: usize) -> (count: usize)
    ensures count == ceil_words(capacity as nat),
    opens_invariants none
    no_unwind
{
    let whole = capacity / 64;
    let remainder = capacity & 63;
    proof { assert(remainder == capacity % 64) by (bit_vector) requires remainder == capacity & 63,; }
    if remainder == 0 { whole } else { whole + 1 }
}

#[inline]
fn mask_for(capacity: usize, word: usize) -> (mask: u64)
    requires word < ceil_words(capacity as nat),
    ensures
        mask == prefix_mask(capacity as nat, word as nat),
        forall|bit: u32| bit < 64 ==> (#[trigger] has_bit(mask, bit) <==> word * 64 + bit < capacity),
    opens_invariants none
    no_unwind
{
    proof {
        assert(word * 64 < capacity) by (nonlinear_arith)
            requires
                capacity == 64 * (capacity / 64) + capacity % 64,
                word < ceil_words(capacity as nat),
            ;
    }
    let remaining = capacity - word * 64;
    let width = if remaining < 64 { remaining } else { 64 };
    let mask = u64::MAX >> (64 - width);
    proof {
        assert forall|bit: u32| bit < 64 implies (#[trigger] has_bit(mask, bit) <==> word * 64 + bit < capacity) by {
            assert(has_bit(mask, bit) <==> bit < width) by (bit_vector)
                requires mask == u64::MAX >> ((64 - width) as u64), 0 < width <= 64, bit < 64,;
        }
    }
    mask
}

} // verus!

#[verus_verify]
impl FreeIds {
    #[verus_spec(result =>
        with Ghost(ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen> -> installed: Tracked<ViewSeen>
        ensures
            installed@@.contains(initial@),
            result.is_ok() ==> {
                let ids = result.unwrap();
                ids.wf() && ids.capacity() == capacity && ids.namespace() == ns
            },
    )]
    pub(super) fn new(capacity: usize) -> Result<Self, StorageError> {
        let length = words_for(capacity);
        let mut words = Vec::new();
        if words.try_reserve_exact(length).is_err() {
            return {
                proof_with! { |= Tracked(initial) }
                Err(StorageError)
            };
        }
        proof_decl! { let tracked mut view = initial; }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant length == ceil_words(capacity as nat), index <= length,
                words@.len() == index, valid_words(words@, capacity, ns), view@.contains(initial@),
            decreases length - index,
        ))]
        while index < length {
            let mask = mask_for(capacity, index);
            proof_decl! { let ghost before = words@; let tracked updated; }
            let word = {
                proof_with! { Ghost(ns), Tracked(view) => Tracked(updated) }
                FreeWord::new(mask)
            };
            words.push(word);
            proof! {
                view = updated;
                assert forall|i: int| 0 <= i < words@.len() implies {
                    let word = #[trigger] words@[i];
                    word.wf() && word.namespace() == ns && word.allowed() == prefix_mask(capacity as nat, i as nat)
                } by {
                    if i < index {
                        assert(words@[i] == before[i]);
                    }
                }
            }
            index += 1;
        }
        let ids = verus_exec_expr! { Self { words, capacity: Ghost(capacity), ns: Ghost(ns) } };
        proof_with! { |= Tracked(view) }
        Ok(ids)
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> scanned: Tracked<(Option<IdLease>, Map<nat, WordIds::samples>)>
        requires self.wf(), bound <= self.capacity(),
        ensures
            final(vs)@.contains(old(vs)@),
            match out {
                Some(id) => {
                    &&& id < bound
                    &&& scanned@.0.is_some()
                    &&& self.owns(id, scanned@.0.unwrap())
                    &&& final(vs)@.contains(scanned@.0.unwrap().release_view)
                },
                None => scanned@.0.is_none() && self.missed(bound, ceil_words(bound as nat), scanned@.1),
            },
    )]
    pub(super) fn take_below(&self, bound: usize) -> Option<usize> {
        let length = words_for(bound);
        let words = &self.words[..length];
        proof_decl! { let tracked mut inspected = Map::tracked_empty(); let ghost initial = vs@; }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant self.wf(), bound <= self.capacity(), length == ceil_words(bound as nat),
                length <= self.words@.len(), index <= length,
                words@ == self.words@.subrange(0, length as int), self.missed(bound, index as nat, inspected),
                initial == old(vs)@, vs@.contains(initial),
            decreases length - index,
        ))]
        while index < length {
            let mask = mask_for(bound, index);
            let word = &words[index];
            proof_decl! { let tracked attempt; }
            let selected = {
                proof_with! { Tracked(&mut *vs) => Tracked(attempt) }
                Self::claim_word(word, mask)
            };
            if let Some(bit) = selected {
                proof! { assert(index * 64 + bit < bound); }
                let id = index * 64 + bit as usize;
                proof_decl! { let tracked lease = attempt.0; }
                return {
                    proof_with! { |= Tracked((lease, inspected)) }
                    Some(id)
                };
            }
            proof! {
                let tracked missed = attempt.1.tracked_unwrap();
                let ghost earlier = inspected;
                inspected.tracked_insert(index as nat, missed);
                assert forall|i: nat| #[trigger] inspected.dom().contains(i) <==> i < index + 1 by {
                    assert(earlier.dom().contains(i) == (i < index));
                }
                assert forall|i: nat| #[trigger] inspected.dom().contains(i) implies {
                    let sample = inspected[i];
                    &&& i < self.words@.len()
                    &&& sample.instance_id() == self.words@[i as int].identity()
                    &&& sample.element().1 & prefix_mask(bound as nat, i) == 0
                } by {
                    if i != index {
                        assert(earlier.dom().contains(i));
                    }
                }
            }
            index += 1;
        }
        proof_with! { |= Tracked((None, inspected)) }
        None
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> held: Tracked<(Option<IdLease>, Option<WordIds::samples>)>
        requires word.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            match out {
                Some(bit) => {
                    &&& bit < 64
                    &&& has_bit(mask, bit)
                    &&& held@.0.is_some()
                    &&& held@.0.unwrap().instance_id() == word.identity()
                    &&& held@.0.unwrap().bit() == bit
                    &&& final(vs)@.contains(held@.0.unwrap().release_view)
                },
                None => held@.0.is_none() && held@.1.is_some()
                    && held@.1.unwrap().instance_id() == word.identity()
                    && held@.1.unwrap().element().1 & mask == 0,
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    fn claim_word(word: &FreeWord, mask: u64) -> Option<u32> {
        proof_decl! { let ghost initial = vs@; let ghost _initial_read; }
        let mut current = {
            proof_with! { Tracked(&mut *vs) => Ghost(_initial_read) }
            word.read()
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant word.wf(), initial == old(vs)@, vs@.contains(initial),
        ))]
        loop {
            let options = current & mask;
            if options == 0 {
                proof_decl! { let tracked seen; }
                current = {
                    proof_with! { Tracked(&mut *vs) => Tracked(seen) }
                    word.sample()
                };
                if current & mask == 0 {
                    proof_decl! { let tracked missed = seen.0; }
                    return {
                        proof_with! { |= Tracked((None, Some(missed))) }
                        None
                    };
                }
                continue;
            }
            let bit = options.trailing_zeros();
            proof! {
                axiom_u64_trailing_zeros(options);
                assert(has_bit(current, bit) && has_bit(mask, bit)) by (bit_vector)
                    requires has_bit(options, bit), options == current & mask, bit < 64,;
            }
            proof_decl! { let tracked claim; }
            let attempt = {
                proof_with! { Tracked(&mut *vs) => Tracked(claim) }
                word.claim(current, bit)
            };
            match attempt {
                Ok(_) => {
                    proof_decl! { let tracked lease = claim.0; }
                    return {
                        proof_with! { |= Tracked((lease, None)) }
                        Some(bit)
                    };
                }
                Err(actual) => current = actual,
            }
        }
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(token): Tracked<IdLease>
        requires self.wf(), self.owns(index, token),
        ensures final(vs)@.contains(old(vs)@),
        no_unwind
    )]
    pub(super) fn release(&self, index: usize) {
        let offset = index & 63;
        proof! { assert(offset == index % 64) by (bit_vector) requires offset == index & 63,; }
        let bit = offset as u32;
        let before = {
            proof_with! { Tracked(vs), Tracked(token) }
            self.words[index / 64].release(bit)
        };
        proof! {
            let ghost mask = 1u64 << bit as u64;
            assert(before & mask == 0) by (bit_vector)
                requires !has_bit(before, bit), bit < 64, mask == 1u64 << bit as u64,;
        }
        debug_assert_eq!(before & (1u64 << bit), 0);
    }
}
