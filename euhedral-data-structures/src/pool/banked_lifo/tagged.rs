// verus: proven
//! Observations and mutations of a tagged head word.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

#[cfg(verus_keep_ghost)]
use super::word::END;
use super::word::cursor;

verus! {

type Key = (CellId, nat, u32);
type Inv = ObjectiveInvariant<Key, AtomicPointsTo<u64>, TagPred>;

pub(super) struct TaggedHead {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "points-to ownership is used only in proofs")]
    invariant: Tracked<Inv>,
}

struct TagPred;

impl InvariantPredicate<Key, AtomicPointsTo<u64>> for TagPred {
    closed spec fn inv(key: Key, pt: AtomicPointsTo<u64>) -> bool {
        let history = pt.hist();
        let last = last_of(pt, key.1);
        &&& pt.loc() == key.0
        &&& contiguous(history, key.1, last)
        &&& forall|at: nat| #[trigger] history.contains_timestamp(at) ==>
            in_range(history.value(at), key.2)
    }
}

pub(super) open spec fn in_range(word: u64, capacity: u32) -> bool {
    (word as u32) < capacity || word as u32 == END
}

impl TaggedHead {
    pub(super) closed spec fn wf(&self) -> bool {
        self.invariant@.constant().0 == self.atomic.loc()
    }

    pub(super) closed spec fn capacity(&self) -> u32 {
        self.invariant@.constant().2
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }
}

broadcast use group_view_history;

} // verus!

#[verus_verify]
impl TaggedHead {
    #[verus_spec(head =>
        with Ghost(ns): Ghost<int>, Ghost(capacity): Ghost<u32>
        requires slot < capacity || slot == END,
        ensures
            head.wf(),
            head.capacity() == capacity,
            head.namespace() == ns,
    )]
    pub(super) fn new(slot: u32) -> Self {
        verus_exec_expr! {{
            let word = cursor(slot, 0);
            let (atomic, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU64::new(word);
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> timestamp <= at <= timestamp by {}
                assert(pt.hist().get(timestamp) == Some((word, view@)));
                last_is_unique(pt, timestamp, timestamp);
            }
            let tracked invariant = Inv::new((atomic.loc(), timestamp, capacity), pt, ns);
            Self { atomic, invariant: Tracked(invariant) }
        }}
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> observation: Ghost<(AtomicPointsTo<u64>, LoadData)>
        requires self.wf(),
        ensures
            in_range(word, self.capacity()),
            observation@.0.loc() == self.loc(),
            load_acquire(observation@.0, old(vs)@, final(vs)@, word, observation@.1.timestamp, observation@.1.message_view),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u64 {
        proof_decl! {
            let ghost point;
            let ghost sample;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => pt => {
                let (word, Ghost(event)) = self.atomic.load(
                    Ordering::Acquire, Tracked(vs), Tracked(&pt),
                );
                result = word;
                proof {
                    point = pt;
                    sample = event;
                }
            });
            result
        }};
        proof_with! { |= Ghost((point, sample)) }
        word
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> observation: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(),
        ensures
            in_range(word, self.capacity()),
            observation@.0.loc() == self.loc(),
            observation@.1.loc() == self.loc(),
            observation@.0.hist().is_max_timestamp(observation@.2.load_timestamp),
            observation@.1.hist().is_max_timestamp(observation@.2.load_timestamp + 1),
            update_success(observation@.0, observation@.1, old(vs)@, final(vs)@, word, word, Ordering::Acquire, observation@.2),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn sample(&self) -> u64 {
        proof_decl! {
            let ghost prior;
            let ghost post;
            let ghost event;
        }
        let word = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => pt => {
                let ghost before = pt;
                let (word, Ghost(step)) = self.atomic.fetch_or(
                    0, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = word;
                proof {
                    let first = self.invariant@.constant().1;
                    let last = last_of(before, first);
                    assert(word | 0u64 == word) by (bit_vector);
                    advance(before, pt, first, last, word, word, step);
                    last_is_unique(pt, first, last + 1);
                    prior = before;
                    post = pt;
                    event = step;
                }
            });
            result
        }};
        proof_with! { |= Ghost((prior, post, event)) }
        word
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>
            -> observation: Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>
        requires self.wf(), in_range(new, self.capacity()),
        ensures
            observation@.0.loc() == self.loc(),
            observation@.1.loc() == self.loc(),
            match result {
                Ok(loaded) => {
                    &&& loaded == expected
                    &&& observation@.0.hist().is_max_timestamp(observation@.2.load_timestamp)
                    &&& observation@.1.hist().is_max_timestamp(observation@.2.load_timestamp + 1)
                    &&& update_success(observation@.0, observation@.1, old(vs)@, final(vs)@, expected, new, Ordering::AcqRel, observation@.2)
                },
                Err(actual) => {
                    &&& actual != expected
                    &&& in_range(actual, self.capacity())
                    &&& update_fail(observation@.0, observation@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, observation@.2)
                },
            },
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn replace(&self, expected: u64, new: u64) -> Result<u64, u64> {
        proof_decl! {
            let ghost prior;
            let ghost post;
            let ghost event;
        }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => pt => {
                let ghost before = pt;
                let (out, Ghost(step)) = self.atomic.compare_exchange(
                    expected, new, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    if out.is_ok() {
                        let first = self.invariant@.constant().1;
                        let last = last_of(before, first);
                        advance(before, pt, first, last, expected, new, step);
                        last_is_unique(pt, first, last + 1);
                    }
                    prior = before;
                    post = pt;
                    event = step;
                }
            });
            result
        }};
        proof_with! { |= Ghost((prior, post, event)) }
        result
    }
}
