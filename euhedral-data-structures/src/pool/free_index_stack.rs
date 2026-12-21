// verus: proven
//! Lock-free, fixed-capacity dense `u32` free-index stack with double-push refusal.
//!
//! Thread safe: [`FreeIndexStack`] is `Send + Sync`, and [`pop`](FreeIndexStack::pop) and
//! [`push`](FreeIndexStack::push) may be called concurrently from any thread.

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
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

mod stack;

#[cfg(verus_keep_ghost)]
pub use super::trusted::free_index_construction::FreeIndexStackInitial;
#[cfg(verus_keep_ghost)]
use super::trusted::free_index_construction::constructor_namespaces;

#[cfg(verus_keep_ghost)]
use super::trusted::free_index_bitmap as bitmap;

#[cfg(verus_keep_ghost)]
use bitmap::{
    WordInitialization, WordMutation, bitmap_owners, carry_word, index, indexed_owners,
    initial_bits, initial_owners, initial_value, install_owner, matches_word, set_bit,
    withdraw_owner, word_count, word_width,
};

use crate::atomics::CachePadded;
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::atomics::verus::padding::padded_inner;

use super::EMPTY_INDEX;
#[cfg(verus_keep_ghost)]
pub use super::banked_lifo::trusted::AvailabilityObservation;
#[cfg(verus_keep_ghost)]
use super::banked_lifo::trusted::{LinkOwner, owns_write};
use super::banked_lifo::{BankedLifo, LifoHead, StorageError};
#[cfg(verus_keep_ghost)]
use super::trusted::history::{advance, contiguous, last_is_unique, last_of};
use super::trusted::{
    FreeIndexBitmapDirectory as LinkDirectory, FreeIndexBitmapInstance, FreeIndexBitmapKey,
    FreeIndexBitmapOwners as Owners, FreeIndexBitmapState, FreeIndexBitmapView as ViewSeen,
};

verus! {

broadcast use group_view_history;

/// Error returned when [`FreeIndexStack::new_full`] or [`FreeIndexStack::new_empty`] receives a
/// capacity above [`FreeIndexStack::MAX_CAPACITY`] or cannot reserve the required storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreeIndexStackCapacityError {
    /// The rejected capacity argument.
    pub requested: u32,
}

/// Lock-free, fixed-capacity LIFO stack of dense `u32` indices in `0..capacity`.
///
/// Reserves storage at construction and performs zero heap allocations on [`pop`](Self::pop) or
/// [`push`](Self::push). Duplicate pushes of already-free indices and out-of-bounds indices are
/// refused with `false` without corrupting the stack.
///
/// Thread safe (`Send + Sync`).
pub struct FreeIndexStack {
    head: CachePadded<LifoHead>,
    lifo: BankedLifo,
    in_use: Bitmap,
}

impl FreeIndexStack {
    /// Largest logical index count supported by the stack.
    pub const MAX_CAPACITY: u32 = EMPTY_INDEX - 1;

    pub closed spec fn slots(&self) -> u32 {
        self.in_use.capacity
    }

    /// The head and bitmap refer to the same allocated links and invariant namespaces.
    pub closed spec fn wf(&self, namespace: int) -> bool {
        let namespaces = constructor_namespaces(namespace);
        let head = padded_inner(self.head);
        &&& self.slots() <= Self::MAX_CAPACITY
        &&& self.lifo.capacity() == self.slots()
        &&& head.uses(&self.lifo, namespaces.links)
        &&& self.lifo.debt_namespace() == namespaces.debt
        &&& head.links() == self.link_directory()
        &&& self.in_use.wf(namespaces.bitmap, self.link_directory())
    }

    /// The physical selector and its history identify this stack.
    pub closed spec fn identity(&self) -> (CellId, InstanceId) {
        padded_inner(self.head).selector_identity()
    }

    /// The physical count observed when the selector uses the cohort.
    pub closed spec fn cohort_location(&self) -> CellId {
        padded_inner(self.head).cohort_location()
    }

    pub(super) closed spec fn link_directory(&self) -> LinkDirectory {
        self.lifo.link_directory()
    }

    pub(super) closed spec fn bitmap_word_location(&self, idx: u32) -> CellId {
        self.in_use.word_location(idx)
    }

    pub(super) open spec fn witnessed_checkout(
        &self, idx: u32, entered: ThreadView, returned: ThreadView, mutation: WordMutation,
    ) -> bool {
        let bit = idx & 63;
        &&& idx < self.slots()
        &&& mutation.bit == bit
        &&& !set_bit(mutation.observed, bit)
        &&& mutation.checks(self.bitmap_word_location(idx), entered, returned,
            mutation.observed | (1u64 << bit), Ordering::Release)
    }

    pub(super) open spec fn witnessed_return(
        &self, idx: u32, accepted: bool, entered: ThreadView, returned: ThreadView, event: Option<WordMutation>,
    ) -> bool {
        if idx >= self.slots() {
            !accepted && event.is_none() && returned == entered
        } else {
            let mutation = event.unwrap();
            let bit = idx & 63;
            &&& event.is_some()
            &&& mutation.bit == bit
            &&& accepted == set_bit(mutation.observed, bit)
            &&& mutation.checks(self.bitmap_word_location(idx), entered, returned,
                mutation.observed & !(1u64 << bit), Ordering::AcqRel)
            &&& !accepted ==> mutation.observed & !(1u64 << bit) == mutation.observed
        }
    }

    /// Returns the fixed capacity of the stack.
    #[inline]
    pub fn capacity(&self) -> (capacity: u32)
        ensures capacity == self.slots(),
    {
        self.in_use.capacity
    }

    /// Whether the request passes the checks before linked storage construction.
    pub closed spec fn requests_storage(capacity: u32) -> bool {
        &&& capacity <= Self::MAX_CAPACITY
        &&& capacity <= usize::MAX
        &&& word_count(capacity as nat) * size_of::<Word>() as nat <= isize::MAX as nat
    }

    pub closed spec fn construction_result(
        result: Result<Self, FreeIndexStackCapacityError>, capacity: u32, full: bool, namespace: int,
        initial_view: ThreadView, state: (ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>),
    ) -> bool {
        &&& state.0@.contains(initial_view)
        &&& state.1.is_some() == result.is_ok()
        &&& state.2@ == Self::requests_storage(capacity)
        &&& match result {
            Ok(stack) => capacity <= Self::MAX_CAPACITY && stack.initialized(capacity, full, namespace, state.0@, state.1.unwrap()),
            Err(error) => error.requested == capacity,
        }
    }

    spec fn initialized(
        &self, capacity: u32, full: bool, namespace: int, view: ThreadView, startup: FreeIndexStackInitial,
    ) -> bool {
        let namespaces = constructor_namespaces(namespace);
        let directory = self.lifo.link_directory();
        let head = padded_inner(self.head);
        let bitmap_owners = if full { Map::empty() } else { startup.owners };
        &&& self.in_use.capacity == capacity
        &&& self.wf(namespace)
        &&& self.identity() == startup.identity()
        &&& BankedLifo::storage_fits(capacity)
        &&& self.lifo.storage_ready(startup.lifo)
        &&& word_count(capacity as nat) * size_of::<Word>() as nat <= isize::MAX as nat
        &&& view.contains(startup.headed)
        &&& startup.headed.contains(startup.allocated)
        &&& head.started(&self.lifo, startup.headed, startup.owners,
            namespaces.links, namespaces.head, namespaces.inline_epoch, full)
        &&& self.in_use.initialized(namespaces.bitmap, directory, full, bitmap_owners, view)
    }
}

} // verus!

#[verus_verify]
impl FreeIndexStack {
    /// Creates a stack containing indices `0..capacity` in ascending order (`0` pops first).
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] if the capacity exceeds the logical limit or
    /// the required storage cannot be reserved.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>)>
        ensures
            Self::construction_result(result, capacity, true, namespace, view@, publication@),
            publication@.0@.contains(view@),
            publication@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                &&& result.unwrap().slots() == capacity && result.unwrap().wf(namespace)
                &&& result.unwrap().identity() == publication@.1.unwrap().identity()
            },
            result.is_err() ==> result.unwrap_err().requested == capacity,
            capacity > Self::MAX_CAPACITY ==> result.is_err() && !publication@.2@,
            capacity == 0 ==> publication@.2@,
            publication@.2@ == Self::requests_storage(capacity),
    )]
    pub fn new_full(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        proof_decl! { let tracked state; }
        let result = {
            proof_with! { Ghost(namespace), Tracked(view) => Tracked(state) }
            Self::new(capacity, true)
        };
        proof_with! { |= Tracked(state) }
        result
    }

    /// Creates an empty stack with all indices `0..capacity` marked checked out so callers may
    /// [`push`](Self::push) each index as it becomes free.
    ///
    /// A `capacity` of `0` succeeds with an empty stack.
    ///
    /// # Errors
    ///
    /// Returns [`FreeIndexStackCapacityError`] if the capacity exceeds the logical limit or
    /// the required storage cannot be reserved.
    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>)>
        ensures
            Self::construction_result(result, capacity, false, namespace, view@, publication@),
            publication@.0@.contains(view@),
            publication@.1.is_some() == result.is_ok(),
            result.is_ok() ==> {
                &&& result.unwrap().slots() == capacity && result.unwrap().wf(namespace)
                &&& result.unwrap().identity() == publication@.1.unwrap().identity()
            },
            result.is_err() ==> result.unwrap_err().requested == capacity,
            capacity > Self::MAX_CAPACITY ==> result.is_err() && !publication@.2@,
            capacity == 0 ==> publication@.2@,
            publication@.2@ == Self::requests_storage(capacity),
    )]
    pub fn new_empty(capacity: u32) -> Result<Self, FreeIndexStackCapacityError> {
        proof_decl! { let tracked state; }
        let result = {
            proof_with! { Ghost(namespace), Tracked(view) => Tracked(state) }
            Self::new(capacity, false)
        };
        proof_with! { |= Tracked(state) }
        result
    }

    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>)>
        ensures Self::construction_result(result, capacity, full, namespace, view@, publication@),
            capacity == 0 ==> publication@.2@,
    )]
    fn new(capacity: u32, full: bool) -> Result<Self, FreeIndexStackCapacityError> {
        proof! {
            assert(word_count(0) == 0);
            assert(Self::requests_storage(0));
        }
        let rejected = FreeIndexStackCapacityError {
            requested: capacity,
        };
        if capacity > Self::MAX_CAPACITY {
            return {
                proof_with! { |= Tracked((view, None, Ghost(false))) }
                Err(rejected)
            };
        }
        proof_decl! { let tracked publication; }
        let stack = {
            proof_with! { Ghost(namespace), Tracked(view) => Tracked(publication) }
            Self::allocate(capacity, full)
        };
        let reject = verus_exec_expr! {
            |_: StorageError| -> (error: FreeIndexStackCapacityError)
                ensures error == rejected,
            { rejected }
        };
        proof_with! { |= Tracked(publication) }
        stack.map_err(reject)
    }

    #[verus_spec(result =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<ViewSeen>
            -> publication: Tracked<(ViewSeen, Option<FreeIndexStackInitial>, Ghost<bool>)>
        requires capacity <= Self::MAX_CAPACITY,
        ensures publication@.0@.contains(view@),
            publication@.1.is_some() == result.is_ok(),
            publication@.2@ == Self::requests_storage(capacity),
            result.is_ok() ==> result.unwrap().initialized(capacity, full, namespace, publication@.0@, publication@.1.unwrap()),
    )]
    #[allow(
        clippy::question_mark,
        reason = "construction failures return the proof view"
    )]
    fn allocate(capacity: u32, full: bool) -> Result<Self, StorageError> {
        let len = match usize::try_from(capacity) {
            Ok(len) => len,
            Err(_) => {
                return {
                    proof_with! { |= Tracked((view, None, Ghost(false))) }
                    Err(StorageError)
                };
            }
        };
        let words = words_for(len);
        if !BankedLifo::array_fits::<Word>(words) {
            return {
                proof_with! { |= Tracked((view, None, Ghost(false))) }
                Err(StorageError)
            };
        }
        proof_decl! {
            let ghost ns = constructor_namespaces(namespace);
            let tracked built;
        }
        let lifo = {
            proof_with! { Ghost(ns.records), Ghost(ns.epochs), Ghost(ns.links), Ghost(ns.debt), Tracked(view) => Tracked(built) }
            BankedLifo::new(capacity, full)
        };
        proof_decl! { let ghost storage_requested = true; }
        if lifo.is_err() {
            return {
                proof_decl! { let tracked failed = (built.0, None::<FreeIndexStackInitial>, Ghost(storage_requested)); }
                proof_with! { |= Tracked(failed) }
                Err(StorageError)
            };
        }
        let lifo = lifo.unwrap();
        proof_decl! {
            let tracked (lifo_view, startup) = built;
            let tracked startup = startup.tracked_unwrap();
            let ghost original = startup.owners();
            let ghost allocated = lifo_view@;
            let ghost directory = lifo.link_directory();
            let tracked (owners, ready) = lifo.split_initial(
                startup, allocated, ns.records, ns.epochs, ns.links, capacity, full,
            );
            let tracked headed;
        }
        let head = {
            proof_with! {
                Ghost(ns.links), Ghost(ns.head), Ghost(ns.inline_epoch), Tracked(owners),
                Tracked(lifo_view) => Tracked(headed)
            }
            lifo.head(full)
        };
        let head = CachePadded::new(head);
        proof_decl! {
            let ghost head_view = headed.1@;
            assert(bitmap::pending_owners(headed.0, headed.0, directory, 0, len as nat, full, head_view));
            let tracked initialized;
        }
        let in_use = {
            proof_with! { Ghost(ns.bitmap), Ghost(directory), Tracked(headed.0), Tracked(headed.1) => Tracked(initialized) }
            Bitmap::allocate(capacity, len, words, full)
        };
        if in_use.is_err() {
            return {
                proof_with! { |= Tracked((initialized, None, Ghost(storage_requested))) }
                Err(StorageError)
            };
        }
        let in_use = in_use.unwrap();
        proof_decl! {
            let tracked startup = FreeIndexStackInitial {
                lifo: ready, owners: original, allocated, headed: head_view,
                identity: padded_inner(head).selector_identity(),
            };
            startup.project_identity();
            let tracked publication = (initialized, Some(startup), Ghost(storage_requested));
        }
        proof_with! { |= Tracked(publication) }
        Ok(Self { head, lifo, in_use })
    }
}

verus! {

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
            mutation@.bit == bit,
            !set_bit(mutation@.observed, bit),
            owns_write(self.directory(), index(self.word(), bit), owner, mutation@.event.store_message_view),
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
                    mutation = WordMutation { before, after: point, event, bit, observed: _old_bits };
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
            evidence@.1@.bit == bit,
            returned_bit == set_bit(evidence@.1@.observed, bit),
            returned_bit == evidence@.0.is_some(),
            returned_bit ==> {
                &&& owns_write(self.directory(), index(self.word(), bit), evidence@.0.unwrap(), final(view)@)
                &&& owns_write(self.directory(), index(self.word(), bit), evidence@.0.unwrap(), evidence@.1@.event.load_message_view)
            },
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
                    mutation = WordMutation { before, after: point, event, bit, observed: old_bits };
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
}

#[verus_verify]
impl FreeIndexStack {
    /// Returns `true` if no free index is currently available.
    #[inline]
    #[verus_spec(empty =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>
            -> observation: Ghost<AvailabilityObservation>
        requires self.wf(namespace),
        ensures final(view)@.contains(old(view)@),
            observation@.during(self.identity(), self.cohort_location(), empty, old(view)@, final(view)@),
            observation@.cohort_decodes(self.slots()),
    )]
    pub fn is_empty(&self) -> bool {
        let head = padded_get(&self.head);
        proof_decl! {
            let ghost invoked = view@;
            let ghost namespaces = constructor_namespaces(namespace);
            let ghost observation;
        }
        let empty = {
            proof_with! { Tracked(view), Ghost(namespaces.links) => Ghost(observation) }
            self.lifo.is_empty(head)
        };
        proof! {
            head.project_emptiness(&self.lifo, empty, invoked, view@, observation);
        }
        proof_with! { |= Ghost(observation) }
        empty
    }

    #[inline]
    #[verus_spec(
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>, Tracked(owner): Tracked<LinkOwner>
            -> mutation: Ghost<WordMutation>
        requires self.wf(namespace), idx < self.slots(),
            owns_write(self.link_directory(), idx as nat, owner, old(view)@),
        ensures final(view)@.contains(old(view)@),
            self.witnessed_checkout(idx, old(view)@, final(view)@, mutation@),
            owns_write(self.link_directory(), idx as nat, owner, mutation@.event.store_message_view),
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
            bitmap::word_for_index(self.in_use.capacity as nat, idx, word, bit);
            assert(self.in_use.words@[word as int].word() == word);
        }
        proof_decl! { let ghost mutation; }
        proof_with! { Tracked(view), Tracked(owner) => Ghost(mutation) }
        self.in_use.words[word].checkout(bit);
        proof_with! { |= Ghost(mutation) }
        ()
    }

    #[inline]
    #[verus_spec(returned_bit =>
        with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>
            -> evidence: Tracked<(Option<LinkOwner>, Ghost<Option<WordMutation>>)>
        requires self.wf(namespace),
        ensures final(view)@.contains(old(view)@),
            evidence@.0.is_some() == returned_bit,
            returned_bit ==> {
                &&& owns_write(self.link_directory(), idx as nat, evidence@.0.unwrap(), final(view)@)
                &&& owns_write(self.link_directory(), idx as nat, evidence@.0.unwrap(),
                    evidence@.1@.unwrap().event.load_message_view)
            },
            self.witnessed_return(idx, returned_bit, old(view)@, final(view)@, evidence@.1@),
        no_unwind
    )]
    fn try_return(&self, idx: u32) -> bool {
        if idx >= self.in_use.capacity {
            return {
                proof_with! { |= Tracked((None, Ghost(None))) }
                false
            };
        }
        let word = (idx as usize) >> 6;
        let bit = idx & 63;
        proof! {
            bitmap::word_for_index(self.in_use.capacity as nat, idx, word, bit);
            assert(self.in_use.words@[word as int].word() == word);
        }
        proof_decl! { let tracked evidence; }
        let returned_bit = {
            proof_with! { Tracked(view) => Tracked(evidence) }
            self.in_use.words[word].try_return(bit)
        };
        proof_decl! { let tracked result; }
        proof! { result = (evidence.0, Ghost(Some(evidence.1@))); }
        proof_with! { |= Tracked(result) }
        returned_bit
    }
}
