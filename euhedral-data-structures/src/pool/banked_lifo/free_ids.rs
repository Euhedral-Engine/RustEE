// verus: proven
//! Reusable metadata IDs with a bounded prefix search.

use super::trusted::IdStart;
#[cfg(verus_keep_ghost)]
use super::trusted::id_model::{IdLease, IdRelease, has_bit};
#[cfg(verus_keep_ghost)]
use super::trusted::id_start::IdDirectory;
#[cfg(verus_keep_ghost)]
use super::trusted::metadata::MetadataVacancy;
#[cfg(verus_keep_ghost)]
use super::trusted::{WordIds, axiom_u64_trailing_zeros};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::prelude::*;

mod word;

use super::trusted::MetadataKey;
pub(super) use word::FreeWord;
#[cfg(verus_keep_ghost)]
use word::initial_zeroes;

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
    #[allow(dead_code, reason = "proofs bind each metadata ID to its reference counter")]
    keys: Ghost<Map<nat, MetadataKey>>,
    #[allow(dead_code, reason = "only proofs open the allocator's startup protocol")]
    startup: Tracked<IdStart::Instance>,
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
        &&& valid_words(self.words@, self.capacity@, self.ns@, self.keys@, self.start_id())
        &&& registered_keys(self.keys@, self.start_id(), self.capacity())
    }

    pub(super) closed spec fn keys(&self) -> Map<nat, MetadataKey> { self.keys@ }

    pub(super) closed spec fn start_id(&self) -> InstanceId { self.startup@.id() }

    pub(super) closed spec fn directory(&self) -> IdDirectory {
        (self.capacity(), self.words@.map_values(|word: FreeWord| (word.loc(), word.identity())))
    }

    pub(super) open spec fn started(&self, ready: IdStart::ready) -> bool {
        &&& ready.instance_id() == self.start_id()
        &&& ready.key() == ()
        &&& ready.value() == self.directory()
        &&& ready.value().0 == self.capacity()
    }

    pub(super) proof fn start(tracked &self, tracked permit: IdStart::unstarted) -> (tracked ready: IdStart::ready)
        requires permit.instance_id() == self.start_id(),
        ensures self.started(ready),
    {
        self.startup.borrow().start(self.directory(), permit)
    }

    pub(super) proof fn registered_key(&self, index: usize)
        requires self.wf(), self.keys().dom().contains(index as nat),
        ensures
            index < self.capacity(),
            self.keys()[index as nat].registry == self.start_id(),
            self.keys()[index as nat].index == index,
    {
    }

    pub(super) proof fn registered_word(&self, index: usize, ready: IdStart::ready)
        requires self.wf(), self.started(ready), index < self.capacity(),
        ensures
            self.word_at(index).is_some(),
            index / 64 < ready.value().1.len(),
            self.word_at(index).unwrap() == ready.value().1[(index / 64) as int],
    {
        assert(index / 64 < self.words@.len()) by (nonlinear_arith)
            requires index < self.capacity(), self.words@.len() == ceil_words(self.capacity() as nat);
        assert(self.directory().1[(index / 64) as int] == (self.words@[(index / 64) as int].loc(), self.words@[(index / 64) as int].identity()));
    }

    pub(super) open spec fn returns_zero(
        &self, index: nat, zero: Option<MetadataVacancy>, view: ThreadView,
    ) -> bool {
        &&& zero.is_some() == self.keys().dom().contains(index)
        &&& zero.is_some() ==> zero.unwrap().ready_at(self.keys()[index], view)
    }

    pub(super) open spec fn owns(&self, index: usize, token: IdLease) -> bool {
        &&& self.word_at(index).is_some()
        &&& self.word_at(index).unwrap().1 == token.instance_id()
        &&& token.bit() == (index % 64) as u32
    }

    pub(super) closed spec fn word_at(&self, index: usize) -> Option<(CellId, InstanceId)> {
        let word = (index / 64) as int;
        if index < self.capacity() && 0 <= word < self.words@.len() {
            Some((self.words@[word].loc(), self.words@[word].identity()))
        } else {
            None
        }
    }

    pub(super) open spec fn released(
        &self, index: usize, release: IdRelease, invoked: ThreadView, returned: ThreadView,
    ) -> bool {
        let cell = self.word_at(index);
        &&& cell.is_some()
        &&& release.witnessed(cell.unwrap().0, cell.unwrap().1, (index % 64) as u32, invoked, returned)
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

pub(super) open spec fn registered_keys(keys: Map<nat, MetadataKey>, registry: InstanceId, capacity: usize) -> bool {
    forall|id: nat| #[trigger] keys.dom().contains(id) ==> id < capacity && keys[id].registry == registry && keys[id].index == id
}

spec fn checked_words(checks: Map<nat, WordIds::samples>, inspected: nat) -> bool {
    forall|index: nat| #[trigger] checks.dom().contains(index) <==> index < inspected
}

spec fn word_ids(keys: Map<nat, MetadataKey>, word: nat) -> Map<u32, nat> {
    let bits = Seq::new(64, |i: int| i as u32).to_set();
    Map::new(bits.filter(|bit: u32| keys.dom().contains((64 * word + bit) as nat)),
        |bit: u32| (64 * word + bit) as nat)
}

spec fn word_keys(keys: Map<nat, MetadataKey>, word: nat) -> Map<u32, MetadataKey> {
    let ids = word_ids(keys, word);
    Map::new(ids.dom(), |bit: u32| keys[ids[bit]])
}

pub(super) open spec fn pending_zeroes(
    keys: Map<nat, MetadataKey>, zeroes: Map<nat, MetadataVacancy>, start: nat, capacity: usize, view: ThreadView,
) -> bool {
    &&& forall|id: nat| #[trigger] zeroes.dom().contains(id) <==> id >= start && keys.dom().contains(id)
    &&& forall|id: nat| #[trigger] zeroes.dom().contains(id) ==> id < capacity && zeroes[id].ready_at(keys[id], view)
}

proof fn extract_word_zeroes(
    keys: Map<nat, MetadataKey>, tracked remaining: &mut Map<nat, MetadataVacancy>,
    word: nat, capacity: usize, mask: u64, initial: ThreadView, view: ThreadView,
) -> (tracked local: Map<u32, MetadataVacancy>)
    requires
        pending_zeroes(keys, *old(remaining), (64 * word) as nat, capacity, initial),
        view.contains(initial),
        forall|bit: u32| bit < 64 ==> (#[trigger] has_bit(mask, bit) <==> 64 * word + bit < capacity),
    ensures
        pending_zeroes(keys, *final(remaining), (64 * (word + 1)) as nat, capacity, initial),
        initial_zeroes(word_keys(keys, word), local, mask, view),
{
    let prior = *remaining;
    let ids = word_ids(keys, word);
    let extracted = keys.dom().filter(|id: nat| 64 * word <= id < 64 * (word + 1));
    assert(extracted.subset_of(prior.dom())) by {
        assert forall|id: nat| #[trigger] extracted.contains(id) implies prior.dom().contains(id) by {}
    };
    let tracked selected = remaining.tracked_remove_keys(extracted);
    assert forall|bit: u32| #[trigger] ids.dom().contains(bit) implies
        bit < 64 && selected.dom().contains(ids[bit]) by {
        let bits = Seq::new(64, |i: int| i as u32);
        assert(bits.contains(bit));
        let i = choose|i: int| 0 <= i < bits.len() && bits[i] == bit;
        assert(bits[i] == i);
    }
    assert forall|a: u32, b: u32| a != b && #[trigger] ids.dom().contains(a) && #[trigger] ids.dom().contains(b)
        implies ids[a] != ids[b] by {}
    let tracked local = Map::tracked_map_keys(selected, ids);
    assert forall|id: nat| #[trigger] remaining.dom().contains(id) <==> id >= 64 * (word + 1) && keys.dom().contains(id) by {}
    assert forall|id: nat| #[trigger] remaining.dom().contains(id) implies
        id < capacity && remaining[id].ready_at(keys[id], initial) by {
        assert(remaining[id] == prior[id]);
    }
    let directory = word_keys(keys, word);
    assert forall|bit: u32| #[trigger] directory.dom().contains(bit) implies {
        &&& bit < 64 && has_bit(mask, bit)
        &&& local[bit].ready_at(directory[bit], view)
    } by {
        let id = ids[bit];
        assert(prior.dom().contains(id));
        assert(local[bit] == selected[id] && selected[id] == prior[id]);
        assert(directory[bit] == keys[id]);
        local[bit].forward(keys[id], initial, view);
    }
    local
}

spec fn valid_words(words: Seq<FreeWord>, capacity: usize, ns: int, keys: Map<nat, MetadataKey>, start: InstanceId) -> bool {
    forall|index: int| 0 <= index < words.len() ==> {
        let word = #[trigger] words[index];
        &&& word.wf()
        &&& word.namespace() == ns
        &&& word.allowed() == prefix_mask(capacity as nat, index as nat)
        &&& word.keys() == word_keys(keys, index as nat)
        &&& word.start_id() == start
    }
}

#[inline]
pub(super) fn words_for(capacity: usize) -> (count: usize)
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
        with Ghost(ns): Ghost<int>, Tracked(initial): Tracked<ViewSeen>, Ghost(keys): Ghost<Map<nat, MetadataKey>>,
            Tracked(zeroes): Tracked<Map<nat, MetadataVacancy>>, Tracked(startup): Tracked<IdStart::Instance>,
            Tracked(start): Tracked<IdStart::unstarted>
            -> installed: Tracked<(ViewSeen, Option<IdStart::unstarted>)>
        requires
            pending_zeroes(keys, zeroes, 0, capacity, initial@),
            start.instance_id() == startup.id(), registered_keys(keys, startup.id(), capacity),
        ensures
            installed@.0@.contains(initial@),
            installed@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                let ids = result.unwrap();
                &&& ids.wf() && ids.capacity() == capacity && ids.namespace() == ns && ids.keys() == keys
                &&& installed@.1.unwrap().instance_id() == ids.start_id()
            },
    )]
    pub(super) fn new(capacity: usize) -> Result<Self, StorageError> {
        let length = words_for(capacity);
        let mut words = Vec::new();
        if words.try_reserve_exact(length).is_err() {
            return {
                proof_with! { |= Tracked((initial, None)) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked mut view = initial;
            let tracked mut remaining = zeroes;
        }
        let mut index = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant length == ceil_words(capacity as nat), index <= length,
                words@.len() == index, valid_words(words@, capacity, ns, keys, startup.id()), view@.contains(initial@),
                pending_zeroes(keys, remaining, (64 * index) as nat, capacity, initial@),
                start.instance_id() == startup.id(), registered_keys(keys, startup.id(), capacity),
            decreases length - index,
        ))]
        while index < length {
            let mask = mask_for(capacity, index);
            proof_decl! { let ghost before = words@; let tracked updated; }
            let word = {
                proof_decl! {
                    let tracked local = extract_word_zeroes(keys, &mut remaining, index as nat, capacity, mask, initial@, view@);
                }
                proof_with! { Ghost(ns), Tracked(view), Ghost(word_keys(keys, index as nat)), Tracked(local), Ghost(startup.id()) => Tracked(updated) }
                FreeWord::new(mask)
            };
            words.push(word);
            proof! {
                view = updated;
                assert forall|i: int| 0 <= i < words@.len() implies {
                    let word = #[trigger] words@[i];
                    word.wf() && word.namespace() == ns && word.allowed() == prefix_mask(capacity as nat, i as nat)
                        && word.keys() == word_keys(keys, i as nat) && word.start_id() == startup.id()
                } by {
                    if i < index {
                        assert(words@[i] == before[i]);
                    }
                }
            }
            index += 1;
        }
        let ids = verus_exec_expr! { Self { words, capacity: Ghost(capacity), ns: Ghost(ns), keys: Ghost(keys), startup: Tracked(startup) } };
        proof_with! { |= Tracked((view, Some(start))) }
        Ok(ids)
    }

    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&IdStart::ready>
            -> scanned: Tracked<(Option<IdLease>, Map<nat, WordIds::samples>, Option<MetadataVacancy>)>
        requires self.wf(), bound <= self.capacity(), self.started(*ready),
        ensures
            final(vs)@.contains(old(vs)@),
            match out {
                Some(id) => {
                    &&& id < bound
                    &&& scanned@.0.is_some()
                    &&& self.owns(id, scanned@.0.unwrap())
                    &&& final(vs)@.contains(scanned@.0.unwrap().release_view)
                    &&& self.returns_zero(id as nat, scanned@.2, final(vs)@)
                },
                None => scanned@.0.is_none() && scanned@.2.is_none() && self.missed(bound, ceil_words(bound as nat), scanned@.1),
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
                self.started(*ready),
                initial == old(vs)@, vs@.contains(initial),
            decreases length - index,
        ))]
        while index < length {
            let mask = mask_for(bound, index);
            let word = &words[index];
            proof_decl! { let tracked attempt; }
            let selected = {
                proof_with! { Tracked(&mut *vs), Tracked(ready) => Tracked(attempt) }
                Self::claim_word(word, mask)
            };
            if let Some(bit) = selected {
                proof! { assert(index * 64 + bit < bound); }
                let id = index * 64 + bit as usize;
                proof_decl! { let tracked lease = attempt.0; let tracked zero = attempt.2; }
                proof! {
                    assert(word.keys() == word_keys(self.keys(), index as nat));
                    let bits = Seq::new(64, |i: int| i as u32);
                    assert(bits[bit as int] == bit);
                    assert(bits.contains(bit));
                    assert(word.keys().dom().contains(bit) == self.keys().dom().contains(id as nat));
                    if zero.is_some() {
                        assert(word.keys()[bit] == self.keys()[id as nat]);
                    }
                }
                return {
                    proof_with! { |= Tracked((lease, inspected, zero)) }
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
        proof_with! { |= Tracked((None, inspected, None)) }
        None
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ready): Tracked<&IdStart::ready>
            -> held: Tracked<(Option<IdLease>, Option<WordIds::samples>, Option<MetadataVacancy>)>
        requires word.wf(), ready.instance_id() == word.start_id(),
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
                    &&& held@.2.is_some() == word.keys().dom().contains(bit)
                    &&& held@.2.is_some() ==> held@.2.unwrap().ready_at(word.keys()[bit], final(vs)@)
                },
                None => held@.0.is_none() && held@.2.is_none() && held@.1.is_some()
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
                ready.instance_id() == word.start_id(),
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
                        proof_with! { |= Tracked((None, Some(missed), None)) }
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
                proof_with! { Tracked(&mut *vs), Tracked(ready) => Tracked(claim) }
                word.claim(current, bit)
            };
            match attempt {
                Ok(_) => {
                    proof_decl! { let tracked lease = claim.0; let tracked zero = claim.2; }
                    return {
                        proof_with! { |= Tracked((lease, None, zero)) }
                        Some(bit)
                    };
                }
                Err(actual) => current = actual,
            }
        }
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(token): Tracked<IdLease>,
            Tracked(zero): Tracked<Option<MetadataVacancy>> -> released: Ghost<IdRelease>
        requires self.wf(), self.owns(index, token), self.returns_zero(index as nat, zero, old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            self.released(index, released@, old(vs)@, final(vs)@),
            self.returns_zero(index as nat, zero, released@.event.store_message_view),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the physical release to the unit return"
    )]
    pub(super) fn release(&self, index: usize) {
        let offset = index & 63;
        proof! { assert(offset == index % 64) by (bit_vector) requires offset == index & 63,; }
        let bit = offset as u32;
        let word = &self.words[index / 64];
        proof! {
            assert(index == 64 * (index / 64) + bit) by (nonlinear_arith)
                requires bit == index % 64, index == 64 * (index / 64) + index % 64,;
            assert(word.keys() == word_keys(self.keys(), (index / 64) as nat));
            let bits = Seq::new(64, |i: int| i as u32);
            assert(bits[bit as int] == bit);
            assert(bits.contains(bit));
        }
        proof_decl! { let ghost released; }
        let before = {
            proof_with! { Tracked(vs), Tracked(token), Tracked(zero) => Ghost(released) }
            word.release(bit)
        };
        proof! {
            let ghost mask = 1u64 << bit as u64;
            assert(before & mask == 0) by (bit_vector)
                requires !has_bit(before, bit), bit < 64, mask == 1u64 << bit as u64,;
        }
        debug_assert_eq!(before & (1u64 << bit), 0);
        proof_with! { |= Ghost(released) }
        ()
    }
}
