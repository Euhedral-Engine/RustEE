// verus: proven
//! Physical bit transitions backed by slot-ownership tokens.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

use super::super::bits::take_low_bit;
#[cfg(verus_keep_ghost)]
use super::history::{contiguous, last_is_unique, last_of};
#[cfg(verus_keep_ghost)]
use super::model::{bit_of, word_of};
use super::trusted::{Availability, ViewSeen};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;

verus! {

broadcast use group_view_history;

type WordState = (AtomicPointsTo<u64>, Availability::words);
type Key = (CellId, InstanceId, nat, nat);
type WordInvariant = ObjectiveInvariant<Key, WordState, WordPred>;

pub(in crate::pool::size_class_pool::available_slots) struct PhysicalWord {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    instance: Tracked<Availability::Instance>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    invariant: Tracked<WordInvariant>,
}

struct WordPred;

impl InvariantPredicate<Key, WordState> for WordPred {
    closed spec fn inv(key: Key, state: WordState) -> bool {
        &&& state.0.loc() == key.0
        &&& state.1.instance_id() == key.1
        &&& state.1.key() == key.2
        &&& contiguous(state.0.hist(), key.3, last_of(state.0, key.3))
        &&& state.0.hist().value(last_of(state.0, key.3)) == state.1.value()
        &&& chained_views(state.0.hist())
    }
}

pub open spec fn chained_views(history: AtomicHistory<u64>) -> bool {
    forall|earlier: nat, later: nat|
        #[trigger] history.get(earlier).is_some() && #[trigger] history.get(later).is_some()
            && earlier <= later
        ==> history.thread_view(later).contains(history.thread_view(earlier))
}

proof fn advance(
    old: AtomicPointsTo<u64>,
    new: AtomicPointsTo<u64>,
    first: nat,
    last: nat,
    before: u64,
    after: u64,
    up: UpdateData,
)
    requires
        contiguous(old.hist(), first, last),
        chained_views(old.hist()),
        up.store_message_view.contains(up.load_message_view),
        up.load_message_view == old.hist().thread_view(up.load_timestamp),
        old.hist().contains_timestamp(up.load_timestamp),
        old.hist().value(up.load_timestamp) == before,
        store_insert_history(old, new, after, up.load_timestamp + 1, up.store_message_view),
    ensures
        up.load_timestamp == last,
        old.hist().value(last) == before,
        new.loc() == old.loc(),
        contiguous(new.hist(), first, last + 1),
        new.hist().value(last + 1) == after,
        chained_views(new.hist()),
{
    super::history::advance(old, new, first, last, before, after, up);
    assert forall|earlier: nat, later: nat|
        #[trigger] new.hist().get(earlier).is_some() && #[trigger] new.hist().get(later).is_some()
            && earlier <= later
        implies new.hist().thread_view(later).contains(new.hist().thread_view(earlier)) by {
        if later == last + 1 {
            if earlier == later {
                ThreadView::contains_refl(new.hist().thread_view(later));
            } else {
                assert(new.hist().get(earlier) == old.hist().get(earlier));
                assert(old.hist().get(last).is_some());
                assert(old.hist().thread_view(last).contains(old.hist().thread_view(earlier)));
                ThreadView::contains_trans(new.hist().thread_view(later),
                    old.hist().thread_view(last), old.hist().thread_view(earlier));
            }
        } else {
            assert(new.hist().get(earlier) == old.hist().get(earlier));
            assert(new.hist().get(later) == old.hist().get(later));
        }
    }

}

impl PhysicalWord {
    pub closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().1 == self.instance@.id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub closed spec fn identity(&self) -> InstanceId {
        self.instance@.id()
    }

    pub closed spec fn word_index(&self) -> nat {
        self.invariant@.constant().2
    }

    pub closed spec fn slots(&self) -> nat {
        self.instance@.capacity()
    }

    pub(in crate::pool::size_class_pool::available_slots) fn new(
        initial: u64,
        Ghost(ns): Ghost<int>,
        Tracked(owner): Tracked<Availability::Instance>,
        Tracked(word_token): Tracked<Availability::words>,
    ) -> (result: Self)
        requires
            word_token.instance_id() == owner.id(),
            word_token.value() == initial,
        ensures
            result.wf(),
            result.namespace() == ns,
            result.identity() == owner.id(),
            result.word_index() == word_token.key(),
            result.slots() == owner.capacity(),
    {
        let (atomic, Tracked(permission), Tracked(view), Ghost(first)) =
            PAtomicWeakU64::new(initial);
        let ghost key: Key = (atomic.loc(), owner.id(), word_token.key(), first);
        proof {
            assert forall|t: nat| #[trigger] permission.hist().contains_timestamp(t)
                <==> first <= t <= first by {}
            assert(permission.hist().get(first) == Some((initial, view@)));
            last_is_unique(permission, first, first);
            assert forall|earlier: nat, later: nat|
                #[trigger] permission.hist().get(earlier).is_some()
                    && #[trigger] permission.hist().get(later).is_some() && earlier <= later
                implies permission.hist().thread_view(later).contains(
                    permission.hist().thread_view(earlier)) by {
                assert(earlier == first && later == first);
                ThreadView::contains_refl(permission.hist().thread_view(first));
            }
        }
        let tracked invariant = WordInvariant::new(key, (permission, word_token), ns);
        Self { atomic, instance: Tracked(owner), invariant: Tracked(invariant) }
    }

    pub(in crate::pool::size_class_pool::available_slots) fn try_claim_with_tokens(
        &self,
        expected: u64,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(reservation): Tracked<Availability::reserved>,
    ) -> (result: (
        Result<u32, u64>,
        Tracked<Result<Availability::owned, Availability::reserved>>,
    ))
        requires
            self.wf(),
            expected != 0,
            reservation.count() == 1,
            reservation.instance_id() == self.identity(),
        ensures
            final(vs)@.contains(old(vs)@),
            match result.0 {
                Ok(bit) => {
                    &&& bit < 64
                    &&& result.1@ is Ok
                    &&& result.1@->Ok_0.element() == self.word_index() * 64 + bit
                    &&& result.1@->Ok_0.element() < self.slots()
                    &&& result.1@->Ok_0.instance_id() == self.identity()
                },
                Err(_) => result.1@ == Err(reservation),
            },
    {
        let (bit, next) = take_low_bit(expected);
        let tracked mut outcome = Err(reservation);
        let result;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, mut word_token) = state;
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (out, Ghost(step)) = self.atomic.compare_exchange(
                expected, next, Ordering::AcqRel, Ordering::Relaxed,
                Tracked(vs), Tracked(&mut pt),
            );
            result = match out { Ok(_) => Ok(bit), Err(actual) => Err(actual) };
            proof {
                if out.is_ok() {
                    advance(prior, pt, key.3, latest, expected, next, step);
                    assert(vs@.contains(step.load_message_view));
                    assert forall|published: nat|
                        (#[trigger] prior.hist().get(published)).is_some()
                        implies vs@.contains(prior.hist().thread_view(published)) by {
                        assert(published <= latest);
                        assert(prior.hist().get(latest).is_some());
                        ThreadView::contains_trans(vs@, step.load_message_view,
                            prior.hist().thread_view(published));
                    }
                    let idx = key.2 * 64 + bit as nat;
                    self.instance.borrow().free_bit_is_valid(key.2, expected, bit as u64, &word_token);
                    assert(word_of(idx) == key.2);
                    assert(bit_of(idx) == bit as u64);
                    assert(next == expected & !(1u64 << bit_of(idx)));
                    let tracked held = outcome.tracked_unwrap_err();
                    let tracked (Tracked(slot), Tracked(updated)) =
                        self.instance.borrow().claim(idx, expected, held, word_token);
                    word_token = updated;
                    outcome = Ok(slot);
                    last_is_unique(pt, key.3, step.load_timestamp + 1);
                }
                state = (pt, word_token);
            }
        });
        (result, Tracked(outcome))
    }

    #[inline]
    pub(in crate::pool::size_class_pool::available_slots) fn read_with_view(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
    ) -> (value: u64)
        requires self.wf(),
        ensures final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let (value, _) =
                self.atomic.load(Ordering::Relaxed, Tracked(vs), Tracked(&state.0));
            result = value;
        });
        result
    }

    pub(in crate::pool::size_class_pool::available_slots) fn sample_with_tokens(&self, Tracked(vs): Tracked<&mut ViewSeen>) -> (value: u64)
        requires self.wf(),
        ensures final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, word_token) = state;
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (value, Ghost(step)) =
                self.atomic.fetch_or(0, Ordering::Relaxed, Tracked(vs), Tracked(&mut pt));
            result = value;
            proof {
                assert(value | 0u64 == value) by (bit_vector);
                advance(prior, pt, key.3, latest, value, value, step);
                last_is_unique(pt, key.3, step.load_timestamp + 1);
                state = (pt, word_token);
            }
        });
        result
    }

    fn publish_return_with_tokens(
        &self,
        idx: u32,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(slot): Tracked<Availability::owned>,
    ) -> (out: Tracked<Availability::pending_credit>)
        requires
            self.wf(),
            word_of(idx as nat) == self.word_index(),
            slot.instance_id() == self.identity(),
            slot.element() == idx as nat,
        ensures
            final(vs)@.contains(old(vs)@),
            out@.instance_id() == self.identity(),
            out@.count() == 1,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let ghost owner_view = vs@;
        let bit = (idx & 63) as u64;
        proof {
            assert(idx & 63u32 == idx % 64u32) by (bit_vector);
            assert(bit == bit_of(idx as nat));
        }
        let mask = 1u64 << bit;
        let tracked returned;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, mut word_token) = state;
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (_value, Ghost(step)) =
                self.atomic.fetch_or(mask, Ordering::Release, Tracked(vs), Tracked(&mut pt));
            proof {
                advance(prior, pt, key.3, latest, _value, _value | mask, step);
                assert(step.store_message_view.contains(owner_view));
                let tracked (Tracked(updated), Tracked(credit)) =
                    self.instance.borrow().publish_return(idx as nat, _value, slot, word_token);
                returned = credit;
                last_is_unique(pt, key.3, step.load_timestamp + 1);
                state = (pt, updated);
            }
        });
        Tracked(returned)
    }

}

} // verus!

#[verus_verify]
impl PhysicalWord {
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>,
            Tracked(slot): Tracked<Availability::owned>
            -> returned: Tracked<Availability::pending_credit>
        requires
            self.wf(),
            word_of(idx as nat) == self.word_index(),
            slot.instance_id() == self.identity(),
            slot.element() == idx as nat,
        ensures
            final(vs)@.contains(old(vs)@),
            returned@.instance_id() == self.identity(),
            returned@.count() == 1,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[cfg_attr(
        not(doc),
        allow(
            clippy::unused_unit,
            reason = "the verified return also carries a credit token"
        )
    )]
    #[inline]
    pub(in crate::pool::size_class_pool::available_slots) fn publish_return(&self, idx: u32) {
        let _returned = verus_exec_expr! {
            self.publish_return_with_tokens(idx, Tracked(vs), Tracked(slot))
        };
        proof_with! { |= _returned }
        ()
    }
}
