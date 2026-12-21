// verus: proven
//! Physical checkout and return accounting for the free-index stack.

use std::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::PAtomicWeakU64;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;

mod stack;

pub use stack::{FreeIndexStack, FreeIndexStackCapacityError};

#[cfg(verus_keep_ghost)]
use super::trusted::free_index_bitmap as bitmap;

#[cfg(verus_keep_ghost)]
use bitmap::{
    WordInitialization, WordMutation, bitmap_owners, carry_word, index, indexed_owners,
    initial_bits, initial_owners, initial_value, install_owner, matches_word, set_bit,
    withdraw_owner, word_count, word_width,
};

use super::banked_lifo::StorageError;
#[cfg(verus_keep_ghost)]
use super::banked_lifo::trusted::{LinkOwner, owns_write};
#[cfg(verus_keep_ghost)]
use super::trusted::history::{advance, contiguous, last_is_unique, last_of};
use super::trusted::{
    FreeIndexBitmapDirectory as LinkDirectory, FreeIndexBitmapInstance, FreeIndexBitmapKey,
    FreeIndexBitmapOwners as Owners, FreeIndexBitmapState, FreeIndexBitmapView as ViewSeen,
};

verus! {

broadcast use group_view_history;

type WordInvariant = ObjectiveInvariant<FreeIndexBitmapKey, FreeIndexBitmapState, WordPred>;

struct WordPred;

impl InvariantPredicate<FreeIndexBitmapKey, FreeIndexBitmapState> for WordPred {
    closed spec fn inv(key: FreeIndexBitmapKey, state: FreeIndexBitmapState) -> bool {
        let (point, owners) = state;
        let last = last_of(point, key.1);
        &&& point.loc() == key.0
        &&& owners.instance_id() == key.5
        &&& contiguous(point.hist(), key.1, last)
        &&& point.hist().get(key.1) == Some((key.6.bits, key.6.view))
        &&& (last == key.1 ==> owners.value() == key.6.owners)
        &&& matches_word(owners.value(), key.4, key.2, key.3, point.hist().value(last),
                point.hist().thread_view(last))
    }
}

struct Word {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "the bitmap invariant is used only in proofs")]
    invariant: Tracked<WordInvariant>,
    #[allow(dead_code, reason = "the link custody is used only in proofs")]
    owners: Tracked<FreeIndexBitmapInstance>,
}

impl Word {
    closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    closed spec fn initial(&self) -> WordInitialization {
        self.invariant@.constant().6
    }

    closed spec fn initialized(&self, full: bool) -> bool {
        let receipt = self.initial();
        &&& receipt.full == full
        &&& receipt.point.loc() == self.loc()
        &&& receipt.point.hist().is_singleton(self.invariant@.constant().1, (receipt.bits, receipt.view))
        &&& receipt.bits == initial_value(self.width(), full)
        &&& initial_owners(receipt.owners, self.directory(), self.word(), self.width(), full, receipt.view)
    }

    closed spec fn word(&self) -> nat {
        self.invariant@.constant().2
    }

    closed spec fn width(&self) -> u32 {
        self.invariant@.constant().3
    }

    closed spec fn directory(&self) -> LinkDirectory {
        self.invariant@.constant().4
    }

    closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    closed spec fn wf(&self) -> bool {
        self.invariant@.constant().0 == self.loc()
            && self.invariant@.constant().5 == self.owners@.id()
    }
}

impl Word {
    fn new(
        width: usize, full: bool, Ghost(namespace): Ghost<int>, Ghost(word): Ghost<nat>,
        Ghost(directory): Ghost<LinkDirectory>, Tracked(owners): Tracked<Owners>,
        Tracked(view): Tracked<ViewSeen>,
    ) -> ((result, initialized): (Self, Tracked<ViewSeen>))
        requires 0 < width <= 64, initial_owners(owners, directory, word, width as u32, full, view@),
        ensures result.wf(), result.namespace() == namespace, result.word() == word,
            result.width() == width, result.directory() == directory,
            result.initialized(full), result.initial().owners == owners,
            result.initial().view == initialized@@, initialized@@.contains(view@),
    {
        let bits = if full { 0 } else { u64::MAX >> (64 - width) };
        let (atomic, Tracked(point), Tracked(initial_view), Ghost(first)) =
            PAtomicWeakU64::new_incl(bits, Tracked(view));
        let tracked (Tracked(storage), Tracked(resident)) =
            bitmap_owners::Instance::initialize(owners, owners);
        let ghost initialization = WordInitialization { point, bits, view: initial_view@, owners, full };
        let ghost key = (atomic.loc(), first, word, width as u32, directory, storage.id(), initialization);
        proof {
            assert(contiguous(point.hist(), first, first));
            last_is_unique(point, first, first);
            initial_bits(bits, width as u32, full);
            carry_word(owners, directory, word, width as u32, view@, initial_view@);
            assert(matches_word(owners, directory, word, width as u32, bits, initial_view@));
        }
        let tracked invariant = WordInvariant::new(key, (point, resident), namespace);
        (Self { atomic, invariant: Tracked(invariant), owners: Tracked(storage) }, Tracked(initial_view))
    }
}

} // verus!

#[verus_verify]
impl Word {
    #[inline]
    #[verus_spec(
        with Tracked(view): Tracked<&mut ViewSeen>, Tracked(owner): Tracked<LinkOwner>
            -> mutation: Ghost<WordMutation>
        requires self.wf(), bit < self.width() <= 64,
            owns_write(self.directory(), index(self.word(), bit), owner, old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            !set_bit(mutation@.observed, bit),
            mutation@.checks(self.loc(), old(view)@, final(view)@,
                mutation@.observed | (1u64 << bit), Ordering::Release),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the physical update to the unit return"
    )]
    fn checkout(&self, bit: u32) {
        let mask = 1u64 << bit;
        proof_decl! { let ghost mutation; }
        verus_exec_expr! {{
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut point, mut owners) = state;
                let ghost before = point;
                let (_old_bits, Ghost(event)) = self.atomic.fetch_or(mask, Ordering::Release, Tracked(view), Tracked(&mut point));
                proof {
                    let ghost first = self.invariant@.constant().1;
                    let ghost last = last_of(before, first);
                    advance(before, point, first, last, _old_bits, _old_bits | mask, event);
                    last_is_unique(point, first, last + 1);
                    assert(event.store_message_view.contains(old(view)@));
                    bitmap::carry_link(self.directory(), index(self.word(), bit), owner,
                        old(view)@, event.store_message_view);
                    install_owner(self.owners.borrow(), &mut owners, owner, self.directory(), self.word(), self.width(),
                        bit, _old_bits, event.load_message_view, event.store_message_view);
                    mutation = WordMutation { before, after: point, event, observed: _old_bits };
                    state = (point, owners);
                }
            });
        }};
        proof_with! { |= Ghost(mutation) }
        ()
    }

    #[inline]
    #[verus_spec(returned_bit =>
        with Tracked(view): Tracked<&mut ViewSeen> -> evidence: Tracked<(Option<LinkOwner>, Ghost<WordMutation>)>
        requires self.wf(), bit < self.width() <= 64,
        ensures
            final(view)@.contains(old(view)@),
            returned_bit == set_bit(evidence@.1@.observed, bit),
            returned_bit == evidence@.0.is_some(),
            returned_bit ==> owns_write(self.directory(), index(self.word(), bit), evidence@.0.unwrap(), final(view)@),
            evidence@.1@.checks(self.loc(), old(view)@, final(view)@,
                evidence@.1@.observed & !(1u64 << bit), Ordering::AcqRel),
            !returned_bit ==> evidence@.1@.observed & !(1u64 << bit) == evidence@.1@.observed,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn try_return(&self, bit: u32) -> bool {
        let mask = 1u64 << bit;
        proof_decl! { let ghost mutation; let tracked returned; }
        let old_bits = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut point, mut owners) = state;
                let ghost before = point;
                let (old_bits, Ghost(event)) = self.atomic.fetch_and(!mask, Ordering::AcqRel, Tracked(view), Tracked(&mut point));
                result = old_bits;
                proof {
                    let ghost first = self.invariant@.constant().1;
                    let ghost last = last_of(before, first);
                    advance(before, point, first, last, old_bits, old_bits & !mask, event);
                    last_is_unique(point, first, last + 1);
                    returned = withdraw_owner(self.owners.borrow(), &mut owners, self.directory(), self.word(), self.width(),
                        bit, old_bits, event.load_message_view, event.store_message_view, view@);
                    mutation = WordMutation { before, after: point, event, observed: old_bits };
                    state = (point, owners);
                }
            });
            result
        }};
        proof! {
            assert((old_bits & mask != 0) == set_bit(old_bits, bit)) by (bit_vector)
                requires bit < 64, mask == 1u64 << bit;
            assert(!set_bit(old_bits, bit) ==> old_bits & !mask == old_bits) by (bit_vector)
                requires bit < 64, mask == 1u64 << bit;
        }
        proof_with! { |= Tracked((returned, Ghost(mutation))) }
        old_bits & mask != 0
    }
}

verus! {

pub(super) struct Bitmap {
    words: Vec<Word>,
    capacity: u32,
}

impl Bitmap {
    pub(super) fn capacity(&self) -> u32 {
        self.capacity
    }

    closed spec fn wf(&self, namespace: int, directory: LinkDirectory) -> bool {
        bitmap_wf(self.words@, self.capacity as nat, namespace, directory)
    }

    closed spec fn initialized(
        &self, namespace: int, directory: LinkDirectory, full: bool,
        owners: Map<nat, LinkOwner>, view: ThreadView,
    ) -> bool {
        initialized_prefix(self.words@, self.capacity as nat, namespace, directory, full, owners, view)
    }

    closed spec fn word_location(&self, idx: u32) -> CellId {
        self.words@[(idx / 64) as int].loc()
    }
}

spec fn bitmap_wf(words: Seq<Word>, capacity: nat, namespace: int, directory: LinkDirectory) -> bool {
    words.len() == word_count(capacity) && shaped_words(words, capacity, namespace, directory)
}

spec fn initialized_prefix(
    words: Seq<Word>, capacity: nat, namespace: int, directory: LinkDirectory, full: bool,
    owners: Map<nat, LinkOwner>, view: ThreadView,
) -> bool {
    &&& shaped_words(words, capacity, namespace, directory)
    &&& forall|i: int| 0 <= i < words.len() ==> {
        let cell = #[trigger] words[i];
        &&& cell.initialized(full)
        &&& indexed_owners(cell.initial().owners, owners, i as nat)
        &&& view.contains(cell.initial().view)
    }
}

spec fn shaped_words(words: Seq<Word>, capacity: nat, namespace: int, directory: LinkDirectory) -> bool {
    forall|i: int| 0 <= i < words.len() ==> {
        let cell = #[trigger] words[i];
        &&& cell.wf()
        &&& cell.word() == i
        &&& cell.width() == word_width(capacity, i as nat)
        &&& cell.namespace() == namespace
        &&& cell.directory() == directory
    }
}

} // verus!

#[verus_spec(count =>
    ensures count == word_count(len as nat),
    opens_invariants none
    no_unwind
)]
fn words_for(len: usize) -> usize {
    let whole = len / 64;
    let remainder = len & 63;
    proof! {
        assert(remainder == len % 64) by (bit_vector) requires remainder == len & 63;
    }
    if remainder == 0 { whole } else { whole + 1 }
}

#[verus_verify]
impl Bitmap {
    #[verus_spec(result =>
    with Ghost(namespace): Ghost<int>, Ghost(directory): Ghost<LinkDirectory>,
        Tracked(owners): Tracked<Map<nat, LinkOwner>>, Tracked(initial): Tracked<ViewSeen>
        -> initialized: Tracked<ViewSeen>
    requires words == word_count(len as nat), len == capacity,
        bitmap::pending_owners(owners, owners, directory, 0, len as nat, full, initial@),
    ensures initialized@@.contains(initial@),
        result.is_ok() ==> result.unwrap().wf(namespace, directory)
            && result.unwrap().capacity == capacity
            && result.unwrap().initialized(namespace, directory, full, owners, initialized@@),
)]
    #[allow(
        clippy::question_mark,
        reason = "a reservation failure returns the original proof view"
    )]
    fn allocate(capacity: u32, len: usize, words: usize, full: bool) -> Result<Self, StorageError> {
        let mut in_use = Vec::new();
        if in_use.try_reserve_exact(words).is_err() {
            return {
                proof_with! { |= Tracked(initial) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let tracked mut view = initial;
            let tracked mut remaining = owners;
        }
        let mut word = 0;
        verus_exec_expr! {
            while word < words
                invariant
                    words == word_count(len as nat), word <= words, in_use@.len() == word,
                    initialized_prefix(in_use@, len as nat, namespace, directory, full, owners, view@),
                    view@.contains(initial@),
                    bitmap::pending_owners(remaining, owners, directory, index(word as nat, 0), len as nat, full, initial@),
                decreases words - word,
            {
                proof {
                    assert(word * 64 < len) by (nonlinear_arith)
                        requires word < words, words == word_count(len as nat);
                }
                let available = len - word * 64;
                let valid_bits = if available < 64 { available } else { 64 };
                let ghost before = in_use@;
                let ghost previous_view = view@;
                let tracked local = bitmap::extract_owners(
                    &mut remaining, owners, directory, word as nat, len as nat, full, initial@, view@,
                );
                proof { assert(valid_bits == word_width(len as nat, word as nat)); }
                let (cell, Tracked(updated)) = Word::new(
                    valid_bits, full, Ghost(namespace), Ghost(word as nat), Ghost(directory),
                    Tracked(local), Tracked(view),
                );
                in_use.push(cell);
                proof {
                    view = updated;
                    assert forall|i: int| 0 <= i < in_use@.len() implies {
                        let entry = #[trigger] in_use@[i];
                        &&& entry.wf() && entry.word() == i && entry.width() == word_width(len as nat, i as nat)
                        &&& entry.namespace() == namespace && entry.directory() == directory
                        &&& entry.initialized(full)
                        &&& indexed_owners(entry.initial().owners, owners, i as nat)
                        &&& view@.contains(entry.initial().view)
                    } by {
                        if i < word {
                            assert(in_use@[i] == before[i]);
                            let installed_view = in_use@[i].initial().view;
                            assert(previous_view.contains(installed_view));
                            ThreadView::contains_trans(view@, previous_view, installed_view);
                        }
                    }
                }
                word += 1;
            }
        };
        proof_with! { |= Tracked(view) }
        Ok(Self {
            words: in_use,
            capacity,
        })
    }

    #[inline]
    #[verus_spec(
        with Ghost(namespace): Ghost<int>, Ghost(directory): Ghost<LinkDirectory>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(owner): Tracked<LinkOwner>
            -> mutation: Ghost<WordMutation>
        requires self.wf(namespace, directory), idx < self.capacity,
            owns_write(directory, idx as nat, owner, old(view)@),
        ensures final(view)@.contains(old(view)@),
            !set_bit(mutation@.observed, idx & 63),
            mutation@.checks(self.word_location(idx), old(view)@, final(view)@,
                mutation@.observed | (1u64 << (idx & 63)), Ordering::Release),
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "the proof attaches the physical update to the unit return"
    )]
    fn check_out(&self, idx: u32) {
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        proof! {
            bitmap::word_for_index(self.capacity as nat, idx, word, bit);
            assert(self.words@[word as int].word() == word);
        }
        proof_decl! { let ghost mutation; }
        proof_with! { Tracked(view), Tracked(owner) => Ghost(mutation) }
        self.words[word].checkout(bit);
        proof_with! { |= Ghost(mutation) }
        ()
    }

    #[inline]
    #[verus_spec(returned_bit =>
        with Ghost(namespace): Ghost<int>, Ghost(directory): Ghost<LinkDirectory>,
            Tracked(view): Tracked<&mut ViewSeen> -> evidence: Tracked<(Option<LinkOwner>, Ghost<Option<WordMutation>>)>
        requires self.wf(namespace, directory),
        ensures final(view)@.contains(old(view)@),
            evidence@.0.is_some() == returned_bit,
            returned_bit ==> owns_write(directory, idx as nat, evidence@.0.unwrap(), final(view)@),
            evidence@.1@.is_some() == (idx < self.capacity),
            idx >= self.capacity ==> !returned_bit && final(view)@ == old(view)@,
            idx < self.capacity ==> {
                let mutation = evidence@.1@.unwrap();
                let bit = idx & 63;
                &&& returned_bit == set_bit(mutation.observed, bit)
                &&& mutation.checks(self.word_location(idx), old(view)@, final(view)@,
                    mutation.observed & !(1u64 << bit), Ordering::AcqRel)
                &&& !returned_bit ==> mutation.observed & !(1u64 << bit) == mutation.observed
            },
        no_unwind
    )]
    fn try_return(&self, idx: u32) -> bool {
        if idx >= self.capacity {
            return {
                proof_with! { |= Tracked((None, Ghost(None))) }
                false
            };
        }
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        proof! {
            bitmap::word_for_index(self.capacity as nat, idx, word, bit);
            assert(self.words@[word as int].word() == word);
        }
        proof_decl! { let tracked evidence; }
        let returned_bit = {
            proof_with! { Tracked(view) => Tracked(evidence) }
            self.words[word].try_return(bit)
        };
        proof_decl! { let tracked result; }
        proof! { result = (evidence.0, Ghost(Some(evidence.1@))); }
        proof_with! { |= Tracked(result) }
        returned_bit
    }
}
