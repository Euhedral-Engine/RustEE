// verus: proven
//! Physical bit transitions backed by slot-ownership tokens.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::multiset::Multiset;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

use super::super::bits::take_low_bit;
#[cfg(verus_keep_ghost)]
use super::history::{
    contiguous, extend_read_log, last_is_unique, last_of, newer_failure, read_log, record_read,
};
#[cfg(verus_keep_ghost)]
use super::model::{bit_of, is_free, word_of};
#[cfg(verus_keep_ghost)]
use super::reads::ReadHistory;
use super::trusted::{Availability, ReadLog, Seen, ViewSeen};
use euhedral_weak_memory::thread_view::ThreadView;

verus! {

broadcast use group_view_history;

type ReturnStamps = (GhostVarAuth<Map<u64, nat>>, GhostVar<Map<u64, nat>>);
type WordState = (AtomicPointsTo<u64>, (Availability::words, (ReturnStamps, ReadLog)));
type Key = (CellId, InstanceId, nat, nat, InstanceId);

#[allow(dead_code, reason = "sampling evidence is used only in proofs")]
pub ghost struct CurrentWord {
    pub index: nat,
    pub bits: u64,
    pub time: nat,
    pub point: AtomicPointsTo<u64>,
}
type WordInvariant = ObjectiveInvariant<Key, WordState, WordPred>;
type WordClaim = (
    Result<u32, u64>,
    Tracked<Result<SlotLease, Availability::reserved>>,
    Tracked<Option<Seen<u64>>>,
);


#[allow(dead_code, reason = "the release publication is used only in proofs")]
pub ghost struct SlotPublication {
    pub instance: InstanceId,
    pub index: nat,
    pub timestamp: nat,
    pub view: ThreadView,
    pub location: CellId,
    pub history: AtomicHistory<u64>,
}

#[allow(dead_code, reason = "the slot lease is used only in proofs")]
pub tracked struct SlotLease {
    tracked token: Availability::owned,
    ghost released_at: nat,
    ghost released_view: ThreadView,
    ghost location: CellId,
    ghost first: nat,
    ghost acquired_history: AtomicHistory<u64>,
}

impl SlotLease {
    pub closed spec fn instance_id(self) -> InstanceId {
        self.token.instance_id()
    }

    pub closed spec fn element(self) -> nat {
        self.token.element()
    }

    pub closed spec fn released_at(self) -> nat {
        self.released_at
    }

    pub closed spec fn released_view(self) -> ThreadView {
        self.released_view
    }

    pub closed spec fn acquired_history(self) -> AtomicHistory<u64> {
        self.acquired_history
    }

    pub closed spec fn location(self) -> CellId {
        self.location
    }

    pub open spec fn observes(self, publication: SlotPublication) -> bool {
        &&& self.instance_id() == publication.instance
        &&& self.element() == publication.index
        &&& self.location() == publication.location
        &&& self.acquired_history().get(publication.timestamp)
            == publication.history.get(publication.timestamp)
        &&& self.acquired_history().get((publication.timestamp - 1) as nat)
            == publication.history.get((publication.timestamp - 1) as nat)
    }

    pub closed spec fn valid_publication(self) -> bool {
        &&& latest_return(self.acquired_history, self.first, bit_of(self.element()), self.released_at())
        &&& self.acquired_history.thread_view(self.released_at()) == self.released_view()
        &&& chained_views(self.acquired_history)
    }

    pub proof fn observes_latest_return(tracked &self, publication: SlotPublication)
        requires
            self.valid_publication(),
            self.observes(publication),
            publication.valid(),
        ensures publication.timestamp <= self.released_at(),
            self.released_view().contains(publication.view),
            publication.timestamp == self.released_at() ==> publication.view == self.released_view(),
    {
        let bit = bit_of(self.element());
        assert(rise(self.acquired_history, publication.timestamp, bit));
        assert(self.acquired_history.get(publication.timestamp).is_some());
        assert(self.acquired_history.get(self.released_at()).is_some());
    }

}

impl SlotPublication {
    pub open spec fn valid(self) -> bool {
        &&& rise(self.history, self.timestamp, bit_of(self.index))
        &&& self.history.thread_view(self.timestamp) == self.view
    }
}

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
        &&& state.1.0.instance_id() == key.1
        &&& state.1.0.key() == key.2
        &&& contiguous(state.0.hist(), key.3, last_of(state.0, key.3))
        &&& state.0.hist().value(last_of(state.0, key.3)) == state.1.0.value()
        &&& chained_views(state.0.hist())
        &&& state.1.1.0.0.id() == state.1.1.0.1.id()
        &&& known_returns(state.0.hist(), key.3, state.1.1.0.0@)
        &&& state.1.1.1.0.id() == key.4
        &&& read_log(state.0.hist(), state.1.1.1, |v: u64| v)
    }
}

pub open spec fn rise(h: AtomicHistory<u64>, at: nat, bit: u64) -> bool {
    &&& at > 0
    &&& h.contains_timestamp(at)
    &&& h.contains_timestamp((at - 1) as nat)
    &&& is_free(h.value(at), bit)
    &&& !is_free(h.value((at - 1) as nat), bit)
}

closed spec fn latest_return(h: AtomicHistory<u64>, first: nat, bit: u64, stamp: nat) -> bool {
    &&& h.contains_timestamp(stamp)
    &&& (stamp == first || rise(h, stamp, bit))
    &&& forall|later: nat| #[trigger] rise(h, later, bit) ==> later <= stamp
}

closed spec fn known_returns(h: AtomicHistory<u64>, first: nat, stamps: Map<u64, nat>) -> bool {
    &&& forall|bit: u64| bit < 64 ==> #[trigger] stamps.dom().contains(bit)
    &&& forall|bit: u64| bit < 64 ==> #[trigger] latest_return(h, first, bit, stamps[bit])
}

proof fn extend_returns(
    old: AtomicHistory<u64>, new: AtomicHistory<u64>, first: nat, last: nat,
    stamps: Map<u64, nat>, before: u64, after: u64, view: ThreadView, changed: Option<u64>,
)
    requires
        known_returns(old, first, stamps),
        old.is_max_timestamp(last), old.value(last) == before,
        new == old.insert(last + 1, after, view),
        forall|bit: u64| bit < 64 ==> (#[trigger] is_free(after, bit) && !is_free(before, bit))
            == (changed == Some(bit)),
    ensures known_returns(new, first, if changed is Some { stamps.insert(changed->0, last + 1) } else { stamps }),
{
    let next = last + 1;
    let updated = if changed is Some { stamps.insert(changed->0, next) } else { stamps };
    assert(new.value(last) == before);
    assert(new.value(next) == after);
    assert forall|bit: u64| bit < 64 implies #[trigger] latest_return(new, first, bit, updated[bit]) by {
        let stamp = updated[bit];
        assert(latest_return(old, first, bit, stamps[bit]));
        if changed == Some(bit) {
            assert(stamp == next);
            assert(rise(new, next, bit));
        } else {
            assert(stamp == stamps[bit]);
            assert(old.contains_timestamp(stamp));
            assert(stamp <= last);
            if stamp != first {
                assert(rise(old, stamp, bit));
                assert(rise(new, stamp, bit));
            }
        }
        assert forall|at: nat| #[trigger] rise(new, at, bit) implies at <= stamp by {
            if at == next {
                assert(changed == Some(bit));
            } else {
                assert(old.contains_timestamp(at));
                assert(at <= last);
                assert(rise(old, at, bit));
            }
        }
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

    pub open spec fn knows(&self, seen: Seen<u64>, bits: u64, view: ThreadView) -> bool {
        seen.applies(self.location(), self.read_id(), view) && seen.value() == bits
    }

    pub closed spec fn location(&self) -> CellId {
        self.atomic.loc()
    }

    pub closed spec fn read_id(&self) -> InstanceId {
        self.invariant@.constant().4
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
        let tracked (Tracked(read_history), Tracked(entries), _) = ReadHistory::Instance::new();
        let ghost key: Key = (atomic.loc(), owner.id(), word_token.key(), first, read_history.id());
        let ghost stamps = Map::new(Set::<u64>::range(0, 64), |bit: u64| first);
        proof {
            assert forall|t: nat| #[trigger] permission.hist().contains_timestamp(t)
                <==> first <= t <= first by {}
            assert(permission.hist().get(first) == Some((initial, view@)));
            assert forall|bit: u64| bit < 64
                implies #[trigger] latest_return(permission.hist(), first, bit, stamps[bit]) by {
                assert(stamps.dom().contains(bit));
                assert(stamps[bit] == first);
                assert forall|at: nat| #[trigger] rise(permission.hist(), at, bit) implies at <= first by {
                    assert(permission.hist().contains_timestamp(at));
                }
            }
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
        let tracked returns = GhostVarAuth::new(stamps);
        let tracked invariant = WordInvariant::new(key, (permission, (word_token, (returns, (read_history, entries)))), ns);
        Self { atomic, instance: Tracked(owner), invariant: Tracked(invariant) }
    }

    pub(in crate::pool::size_class_pool::available_slots) fn try_claim_with_tokens(
        &self,
        expected: u64,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(reservation): Tracked<Availability::reserved>,
        Tracked(seen): Tracked<Seen<u64>>,
    ) -> (result: WordClaim)
        requires
            self.wf(),
            expected != 0,
            self.knows(seen, expected, vs@),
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
                    &&& final(vs)@.contains(result.1@->Ok_0.released_view())
                    &&& result.1@->Ok_0.valid_publication()
                    &&& result.2@ is None
                },
                Err(actual) => {
                    &&& result.1@ == Err(reservation)
                    &&& result.2@ is Some
                    &&& result.2@->0.time() > seen.time()
                    &&& self.knows(result.2@->0, actual, final(vs)@)
                },
            },
    {
        let (bit, next) = take_low_bit(expected);
        let tracked mut outcome = Err(reservation);
        let tracked mut failure = None;
        let ghost before_view = vs@;
        let result;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, (mut word_token, (returns, mut reads))) = state;
            let ghost stamps = returns.0@;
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
                    let idx = key.2 * 64 + bit as nat;
                    self.instance.borrow().free_bit_is_valid(key.2, expected, bit as u64, &word_token);
                    assert(word_of(idx) == key.2);
                    assert(bit_of(idx) == bit as u64);
                    assert(next == expected & !(1u64 << bit_of(idx)));
                    let tracked held = outcome.tracked_unwrap_err();
                    let tracked (Tracked(slot), Tracked(updated)) =
                        self.instance.borrow().claim(idx, expected, held, word_token);
                    word_token = updated;
                    assert(stamps.dom().contains(bit as u64));
                    let released_at = stamps[bit as u64];
                    assert(latest_return(prior.hist(), key.3, bit as u64, released_at));
                    assert(prior.hist().contains_timestamp(released_at));
                    assert(released_at <= latest);
                    assert(prior.hist().get(released_at).is_some());
                    assert(prior.hist().get(latest).is_some());
                    let released_view = prior.hist().thread_view(released_at);
                    assert(prior.hist().thread_view(latest) == step.load_message_view);
                    assert(step.load_message_view.contains(released_view));
                    ThreadView::contains_trans(vs@, step.load_message_view, released_view);
                    outcome = Ok(SlotLease { token: slot, released_at, released_view,
                        location: key.0, first: key.3, acquired_history: prior.hist() });
                    let removed = bit as u64;
                    assert forall|b: u64| b < 64 && #[trigger] is_free(next, b)
                        implies is_free(expected, b) by {
                        assert(is_free(next, b) ==> is_free(expected, b)) by (bit_vector)
                            requires next == expected & !(1u64 << removed), removed < 64, b < 64;
                    }
                    extend_returns(prior.hist(), pt.hist(), key.3, latest, stamps,
                        expected, next, step.store_message_view, None);
                    extend_read_log(prior.hist(), pt.hist(), reads, |v: u64| v,
                        step.load_timestamp + 1, next, step.store_message_view);
                    last_is_unique(pt, key.3, step.load_timestamp + 1);
                } else {
                    let actual = out->Err_0;
                    newer_failure(prior, before_view, &reads, &seen, |v: u64| v,
                        actual, step.load_timestamp);
                    failure = Some(record_read(prior, &mut reads, |v: u64| v,
                        step.load_timestamp, actual));
                    assert(self.knows(failure->0, actual, vs@));
                }
                state = (pt, (word_token, (returns, reads)));
            }
        });
        (result, Tracked(outcome), Tracked(failure))
    }

    #[inline]
    pub(in crate::pool::size_class_pool::available_slots) fn read_with_view(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
    ) -> (out: (u64, Tracked<Seen<u64>>))
        requires self.wf(),
        ensures final(vs)@.contains(old(vs)@), self.knows(out.1@, out.0, final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        let tracked seen;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (pt, (word_token, (returns, mut reads))) = state;
            let (value, Ghost(ld)) = self.atomic.load(Ordering::Relaxed, Tracked(vs), Tracked(&pt));
            result = value;
            proof {
                seen = record_read(pt, &mut reads, |v: u64| v, ld.timestamp, value);
                assert(self.knows(seen, value, vs@));
                state = (pt, (word_token, (returns, reads)));
            }
        });
        (result, Tracked(seen))
    }

    pub(in crate::pool::size_class_pool::available_slots) fn sample_with_tokens(
        &self,
        Tracked(vs): Tracked<&mut ViewSeen>,
    ) -> (out: (u64, Tracked<Seen<u64>>, Ghost<CurrentWord>))
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.knows(out.1@, out.0, final(vs)@),
            out.2@.index == self.word_index(),
            out.2@.bits == out.0,
            out.2@.time == out.1@.time(),
            out.2@.point.loc() == self.location(),
            out.2@.point.hist().is_max_timestamp(out.2@.time),
            out.2@.point.hist().value(out.2@.time) == out.0,
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        let tracked seen;
        let ghost sample;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, (word_token, (returns, mut reads))) = state;
            let ghost stamps = returns.0@;
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (value, Ghost(step)) =
                self.atomic.fetch_or(0, Ordering::Relaxed, Tracked(vs), Tracked(&mut pt));
            result = value;
            proof {
                assert(value | 0u64 == value) by (bit_vector);
                advance(prior, pt, key.3, latest, value, value, step);
                sample = CurrentWord { index: key.2, bits: value, time: latest, point: prior };
                assert(prior.hist().is_max_timestamp(latest));
                seen = record_read(prior, &mut reads, |v: u64| v, latest, value);
                assert(self.knows(seen, value, vs@));
                extend_read_log(prior.hist(), pt.hist(), reads, |v: u64| v,
                    step.load_timestamp + 1, value, step.store_message_view);
                extend_returns(prior.hist(), pt.hist(), key.3, latest, stamps,
                    value, value, step.store_message_view, None);
                last_is_unique(pt, key.3, step.load_timestamp + 1);
                state = (pt, (word_token, (returns, reads)));
            }
        });
        (result, Tracked(seen), Ghost(sample))
    }

    pub(in crate::pool::size_class_pool::available_slots) fn publish_return(
        &self,
        idx: u32,
        Tracked(vs): Tracked<&mut ViewSeen>,
        Tracked(slot): Tracked<SlotLease>,
    ) -> (out: (Tracked<Availability::pending_credit_multiset>, Ghost<SlotPublication>))
        requires
            self.wf(),
            word_of(idx as nat) == self.word_index(),
            slot.instance_id() == self.identity(),
            slot.element() == idx as nat,
            vs@.contains(slot.released_view()),
        ensures
            final(vs)@.contains(old(vs)@),
            out.0@.instance_id() == self.identity(),
            out.0@.multiset() == Multiset::singleton(idx as nat),
            out.1@.instance == self.identity(),
            out.1@.index == idx,
            out.1@.view.contains(old(vs)@),
            out.1@.valid(),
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
        let ghost publication;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let tracked (mut pt, (word_token, ((mut authority, mut handle), reads))) = state;
            let ghost stamps = authority@;
            let ghost key = self.invariant@.constant();
            let ghost latest = last_of(pt, key.3);
            let ghost prior = pt;
            let (_value, Ghost(step)) =
                self.atomic.fetch_or(mask, Ordering::Release, Tracked(vs), Tracked(&mut pt));
            proof {
                advance(prior, pt, key.3, latest, _value, _value | mask, step);
                assert(step.store_message_view.contains(owner_view));
                self.instance.borrow().owned_bit_is_clear(idx as nat, _value, &slot.token, &word_token);
                let tracked (Tracked(updated), Tracked(credit)) =
                    self.instance.borrow().publish_return(idx as nat, _value, slot.token, word_token);
                returned = credit;
                last_is_unique(pt, key.3, step.load_timestamp + 1);
                let published = step.load_timestamp + 1;
                publication = SlotPublication {
                    instance: key.1, index: idx as nat, timestamp: published,
                    view: step.store_message_view, location: key.0, history: pt.hist(),
                };
                let stamped = stamps.insert(bit, published);
                let after = _value | mask;
                assert forall|other: u64| other < 64 implies
                    (#[trigger] is_free(after, other) && !is_free(_value, other)) == (other == bit) by {
                    assert((is_free(after, other) && !is_free(_value, other)) == (other == bit)) by (bit_vector)
                        requires after == _value | (1u64 << bit), other < 64, bit < 64,
                            !is_free(_value, bit);
                }
                assert(rise(pt.hist(), published, bit));
                extend_returns(prior.hist(), pt.hist(), key.3, latest, stamps,
                    _value, after, step.store_message_view, Some(bit));
                authority.update(&mut handle, stamped);
                extend_read_log(prior.hist(), pt.hist(), reads, |v: u64| v,
                    published, _value | mask, step.store_message_view);
                state = (pt, (updated, ((authority, handle), reads)));
            }
        });
        (Tracked(returned), Ghost(publication))
    }

}

} // verus!
