// verus: proven
//! Observations and mutations of a tagged head word.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ViewSeen;

#[cfg(verus_keep_ghost)]
use super::trusted::gate_model::publish_bank;
use super::trusted::{Activation, GateModel, Published};
use super::word::cursor;
#[cfg(verus_keep_ghost)]
use super::word::{COHORT, END, FROZEN};

verus! {

type BankIds = (InstanceId, InstanceId);
type Key = (CellId, nat, u32, BankIds);
type BankModels = (GateModel::Instance, GateModel::Instance);
type Recent = (Option<Published>, Option<Published>);
type Contents = (AtomicPointsTo<u64>, (Option<Activation>, Recent));
type Inv = ObjectiveInvariant<Key, Contents, TagPred>;

pub(super) struct TaggedHead {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "points-to ownership is used only in proofs")]
    invariant: Tracked<Inv>,
    #[allow(dead_code, reason = "bank state machines are used only in proofs")]
    models: Tracked<BankModels>,
}

struct TagPred;

impl InvariantPredicate<Key, Contents> for TagPred {
    closed spec fn inv(key: Key, contents: Contents) -> bool {
        let (pt, (permit, recent)) = contents;
        let history = pt.hist();
        let last = last_of(pt, key.1);
        &&& pt.loc() == key.0
        &&& contiguous(history, key.1, last)
        &&& recent.0.is_some() ==> recent.0.unwrap().instance_id() == key.3.0
        &&& recent.1.is_some() ==> recent.1.unwrap().instance_id() == key.3.1
        &&& tag(history.value(last)) < FROZEN ==> {
            let current = history.value(last);
            let published = if tag(current) & 1 == 0 { recent.0 } else { recent.1 };
            &&& permit.is_some()
            &&& permit.unwrap().instance_id() == bank_of(key.3, current)
            &&& published.is_some()
            &&& permit.unwrap().value() == (published.unwrap().element(), true)
        }
        &&& tag(history.value(last)) == FROZEN ==> permit.is_none()
        &&& forall|at: nat| #[trigger] history.contains_timestamp(at) ==>
            in_range(history.value(at), key.2)
    }
}

pub(super) open spec fn tag(word: u64) -> u32 {
    (word >> 32) as u32
}

pub(super) open spec fn bank_of(ids: BankIds, word: u64) -> InstanceId {
    if tag(word) & 1 == 0 { ids.0 } else { ids.1 }
}

pub(super) open spec fn same_bank(word: u64, updated: u64) -> bool {
    tag(word) & 1 == tag(updated) & 1
}

pub(super) open spec fn valid_step(ids: BankIds, old: u64, new: u64, input: Option<Activation>) -> bool {
    if tag(old) == FROZEN {
        &&& old as u32 == new as u32
        &&& if tag(new) == COHORT {
            input.is_none()
        } else {
            tag(new) < 2 && input.is_some()
                && input.unwrap().instance_id() == bank_of(ids, new)
                && !input.unwrap().value().1
        }
    } else {
        &&& tag(old) < FROZEN
        &&& input.is_none()
        &&& if tag(new) == COHORT {
            old as u32 == new as u32
        } else if tag(new) == FROZEN {
            tag(old) >= FROZEN - 2
        } else {
            tag(old) < FROZEN - 2
                && tag(new) == (tag(old) + 2) as u32
                && same_bank(old, new)
        }
    }
}

pub(super) open spec fn in_range(word: u64, capacity: u32) -> bool {
    (word as u32) < capacity || word as u32 == END
}

impl TaggedHead {
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().3 == (self.models@.0.id(), self.models@.1.id())
    }

    pub(super) closed spec fn capacity(&self) -> u32 {
        self.invariant@.constant().2
    }

    pub(super) closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn banks(&self) -> BankIds {
        self.invariant@.constant().3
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
        with Ghost(ns): Ghost<int>, Ghost(capacity): Ghost<u32>,
            Tracked(models): Tracked<BankModels>, Tracked(activation): Tracked<Activation>
        requires
            slot < capacity || slot == END,
            activation.instance_id() == models.0.id(),
            activation.value() == (0nat, false),
        ensures
            head.wf(),
            head.capacity() == capacity,
            head.namespace() == ns,
            head.banks() == (models.0.id(), models.1.id()),
    )]
    pub(super) fn new(slot: u32) -> Self {
        verus_exec_expr! {{
            let word = cursor(slot, 0);
            let (atomic, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU64::new(word);
            let ghost banks = (models.0.id(), models.1.id());
            proof {
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    <==> timestamp <= at <= timestamp by {}
                assert(pt.hist().get(timestamp) == Some((word, view@)));
                last_is_unique(pt, timestamp, timestamp);
                let initial_tag = tag(word);
                assert(initial_tag & 1 == 0) by (bit_vector) requires initial_tag == 0,;
                assert(bank_of(banks, word) == banks.0);
                assert forall|at: nat| #[trigger] pt.hist().contains_timestamp(at)
                    implies in_range(pt.hist().value(at), capacity) by {
                    assert(at == timestamp);
                }
            }
            let tracked (Tracked(active), Tracked(published)) = models.0.publish(0, activation);
            let tracked invariant = Inv::new(
                (atomic.loc(), timestamp, capacity, banks),
                (pt, (Some(active), (Some(published), None))),
                ns,
            );
            Self { atomic, invariant: Tracked(invariant), models: Tracked(models) }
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
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (pt, _) = &contents;
                let (word, Ghost(event)) = self.atomic.load(
                    Ordering::Acquire, Tracked(vs), Tracked(pt),
                );
                result = word;
                proof {
                    point = *pt;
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
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut pt, permit) = contents;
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
                    contents = (pt, permit);
                }
            });
            result
        }};
        proof_with! { |= Ghost((prior, post, event)) }
        word
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(input): Tracked<Option<Activation>>
            -> receipt: Tracked<(Ghost<(AtomicPointsTo<u64>, AtomicPointsTo<u64>, UpdateData)>, Option<Activation>)>
        requires self.wf(), in_range(new, self.capacity()), valid_step(self.banks(), expected, new, input),
        ensures ({
            let observation = receipt@.0;
            let returned = receipt@.1;
            &&& observation@.0.loc() == self.loc()
            &&& observation@.1.loc() == self.loc()
            &&& final(vs)@.contains(old(vs)@)
            &&& match result {
                Ok(loaded) => {
                    &&& loaded == expected
                    &&& observation@.0.hist().is_max_timestamp(observation@.2.load_timestamp)
                    &&& observation@.1.hist().is_max_timestamp(observation@.2.load_timestamp + 1)
                    &&& update_success(observation@.0, observation@.1, old(vs)@, final(vs)@, expected, new, Ordering::AcqRel, observation@.2)
                    &&& (returned.is_some() <==> tag(new) == FROZEN)
                    &&& returned.is_some() ==> returned.unwrap().instance_id() == bank_of(self.banks(), expected)
                        && returned.unwrap().value().1
                },
                Err(actual) => {
                    &&& actual != expected
                    &&& in_range(actual, self.capacity())
                    &&& update_fail(observation@.0, observation@.1, old(vs)@, final(vs)@, actual, Ordering::Acquire, observation@.2)
                    &&& returned == input
                },
            }
        }),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn replace(&self, expected: u64, new: u64) -> Result<u64, u64> {
        proof_decl! {
            let ghost prior;
            let ghost post;
            let ghost event;
            let tracked returned;
        }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => contents => {
                let tracked (mut pt, (mut permit, mut recent)) = contents;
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
                        if tag(new) == FROZEN {
                            returned = permit;
                            permit = None;
                        } else if tag(expected) == FROZEN && tag(new) < FROZEN {
                            let tracked activation = input.tracked_unwrap();
                            let new_tag = tag(new);
                            assert(new_tag < 2);
                            assert(new_tag & 1 == new_tag) by (bit_vector) requires new_tag < 2,;
                            if new_tag == 0 {
                                let tracked (active, published) = publish_bank(
                                    &self.models.borrow().0, recent.0, activation,
                                );
                                permit = Some(active);
                                recent.0 = Some(published);
                            } else {
                                let tracked (active, published) = publish_bank(
                                    &self.models.borrow().1, recent.1, activation,
                                );
                                permit = Some(active);
                                recent.1 = Some(published);
                            }
                            returned = None;
                        } else {
                            returned = None;
                        }
                    } else {
                        returned = input;
                    }
                    prior = before;
                    post = pt;
                    event = step;
                    contents = (pt, (permit, recent));
                }
            });
            result
        }};
        proof_with! { |= Tracked((Ghost((prior, post, event)), returned)) }
        result
    }
}
