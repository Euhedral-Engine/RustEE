// verus: proven
//! Closing admission and retiring the last live offer both publish prior queue work.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::Resource;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::u64_specs;

#[cfg(verus_keep_ghost)]
#[path = "verus/ledger.rs"]
pub mod ledger;
#[cfg(verus_keep_ghost)]
pub use ledger::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

#[allow(dead_code, reason = "erased accounting units")]
pub ghost struct Balance {
    pub active: nat,
    pub free: nat,
}

impl ResourceAlgebra for Balance {
    open spec fn valid(self) -> bool { self.active <= MASK && self.free <= MASK }

    open spec fn op(a: Self, b: Self) -> Self {
        Self { active: a.active + b.active, free: a.free + b.free }
    }

    proof fn commutative(a: Self, b: Self) {}
    proof fn associative(a: Self, b: Self, c: Self) {}
    proof fn valid_op(a: Self, b: Self) {}
}

pub type Credit = Resource<Balance>;

pub const CLOSED: u64 = 1u64 << 63;
pub const MASK: u64 = !CLOSED;
type Point = AtomicPointsTo<u64>;
pub type Started = GhostVar<Option<nat>>;
type Key = (Point, Loc, Loc);
type State = (Point, (Ghost<nat>, (Credit, GhostVarAuth<Option<nat>>)));
struct Offers;

impl InvariantPredicate<Key, State> for Offers {
    open spec fn inv(key: Key, s: State) -> bool {
        let h = s.0.hist();
        &&& s.0.loc() == key.0.loc()
        &&& s.1.1.0.loc() == key.1
        &&& s.1.1.1.id() == key.2
        &&& s.1.1.0.value() == held(h.value(s.1.0@))
        &&& match s.1.1.1@ {
            None => s.0 == key.0 && h.is_singleton(s.1.0@, (0u64, h.thread_view(s.1.0@))),
            Some(t) => chain(h, t, s.1.0@),
        }
    }
}

pub struct Gate {
    word: PAtomicWeakU64,
    #[allow(dead_code, reason = "erased offer ledger")]
    inv: Tracked<ObjectiveInvariant<Key, State, Offers>>,
}

#[allow(dead_code, reason = "only proofs inspect the write")]
pub ghost struct Write {
    pub prior: Point,
    pub next: Point,
    pub before: ThreadView,
    pub after: ThreadView,
    pub value: u64,
    pub written: u64,
    pub update: UpdateData,
}

pub type Sample = (Point, u64, nat);
pub type Admission = Result<Write, Sample>;
pub type Initial = (ViewSeen, Started, Credit);

impl Gate {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool { self.inv@.constant().0.loc() == self.word.loc() }

    pub closed spec fn loc(&self) -> CellId { self.word.loc() }
    pub closed spec fn bank(&self) -> Loc { self.inv@.constant().1 }
    pub closed spec fn stamp(&self, v: ThreadView) -> Option<nat> {
        self.inv@.constant().0.get_timestamp(v)
    }

    pub closed spec fn cold(&self, init: Initial) -> bool {
        &&& init.1.id() == self.inv@.constant().2
        &&& init.1@.is_none()
        &&& init.2.loc() == self.bank() && init.2.value() == (Balance { active: 0, free: MASK as nat })
        &&& self.stamp(init.0@).is_some()
        &&& self.inv@.constant().0.hist().is_singleton(self.stamp(init.0@).unwrap(), (0u64, init.0@))
    }

    pub closed spec fn ready(&self, started: Started, view: ThreadView) -> bool {
        &&& started.id() == self.inv@.constant().2 && started@.is_some()
        &&& self.stamp(view).is_some() && started@.unwrap() <= self.stamp(view).unwrap()
    }

    pub proof fn later(&self, started: Started, before: ThreadView, after: ThreadView)
        requires self.ready(started, before), after.contains(before)
        ensures self.ready(started, after)
    {
        self.inv@.constant().0.get_timestamp_monotonic(after, before);
    }

    pub open spec fn changed(&self, c: Write, order: Ordering, base: nat) -> bool {
        &&& c.prior.loc() == self.loc()
        &&& c.update.success_order == order
        &&& update_success(c.prior, c.next, c.before, c.after, c.value, c.written, order, c.update)
        &&& chain(c.prior.hist(), base, c.update.load_timestamp)
    }

    #[inline]
    pub fn new() -> ((gate, init): (Self, Tracked<Initial>))
        ensures gate.cold(init@)
    {
        let (word, Tracked(pt), Tracked(view), Ghost(tip)) = PAtomicWeakU64::new(0);
        let tracked (auth, start) = GhostVarAuth::new(None);
        assert(0u64 & MASK == 0) by(bit_vector);
        let tracked (bank, free) = Credit::alloc(Balance { active: MASK as nat, free: MASK as nat }).split(
            held(0), Balance { active: 0, free: MASK as nat });
        let tracked inv = ObjectiveInvariant::new((pt, bank.loc(), start.id()), (pt, (Ghost(tip), (bank, auth))), 0);
        (Gate { word, inv: Tracked(inv) }, Tracked((view, start, free)))
    }

    #[inline]
    pub fn start(&self, workers: usize, Tracked(initial): Tracked<Initial>)
        -> (out: Tracked<(Initial, Ghost<Point>)>)
        requires self.cold(initial)
        ensures
            self.ready(out@.0.1, out@.0.0@),
            out@.0.2 == initial.2, self.capacity(out@.0.2, MASK as nat),
            out@.1@.loc() == self.loc(),
            out@.1@.hist().get_value(out@.0.1@.unwrap()) == Some(if workers == 0 { CLOSED } else { 0u64 }),
    {
        proof { use_type_invariant(self); }
        let tracked (mut view, mut start, free) = initial;
        let ghost mut point;
        if workers == 0 {
            open_atomic_invariant!(self.inv.borrow().inner() => s => {
                proof { s.1.1.1.agree(&start); }
                let Ghost(store) = self.word.store(CLOSED, Ordering::Release, Tracked(&mut view), Tracked(&mut s.0));
                proof {
                    let t = store.timestamp;
                    s.1.1.1.update(&mut start, Some(t));
                    assert(s.1.0@ < t);
                    assert forall|k: nat| #[trigger] s.0.hist().contains_timestamp(k) implies k <= t by {}
                    assert(chain(s.0.hist(), t, t));
                    assert(held(CLOSED) == held(0)) by { assert(CLOSED & MASK == 0 && 0u64 & MASK == 0) by(bit_vector); }
                    s.1.0 = Ghost(t);
                    point = s.0;
                }
            });
        } else {
            open_atomic_invariant!(self.inv.borrow().inner() => s => {
                proof {
                    s.1.1.1.agree(&start);
                    s.1.1.1.update(&mut start, Some(s.1.0@));
                    point = s.0;
                }
            });
        }
        Tracked(((view, start, free), Ghost(point)))
    }

    #[inline]
    pub fn read(&self, order: Ordering, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((value, sample): (u64, Ghost<Sample>))
        requires order == Ordering::Acquire || order == Ordering::SeqCst || order == Ordering::Relaxed,
        ensures
            sample@.0.loc() == self.loc(), sample@.1 == value,
            sample@.0.hist().get_value(sample@.2) == Some(value),
            final(view)@.contains(old(view)@),
            order != Ordering::Relaxed ==> final(view)@.contains(sample@.0.hist().thread_view(sample@.2)),
    {
        proof { use_type_invariant(self); }
        let result;
        open_atomic_invariant!(self.inv.borrow().inner() => s => {
            let (value, Ghost(load)) = self.word.load(order, Tracked(view), Tracked(&s.0));
            result = (value, Ghost((s.0, value, load.timestamp)));
        });
        result
    }
    pub open spec fn token(&self, c: Credit, live: bool) -> bool {
        c.loc() == self.bank() && c.value() == ticket(live)
    }

    #[inline]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn enter(&self, Tracked(started): Tracked<&Started>, Tracked(initial_unit): Tracked<Credit>,
        Tracked(view): Tracked<&mut ViewSeen>)
        -> ((ok, result, right): (bool, Ghost<Admission>, Tracked<Credit>))
        requires self.ready(*started, old(view)@), self.token(initial_unit, false)
        ensures
            final(view)@.contains(old(view)@), self.token(right@, ok),
            ok == result@.is_ok(),
            result@ matches Ok(c) ==> self.changed(c, Ordering::AcqRel, started@.unwrap())
                && c.after == final(view)@ && c.value & CLOSED == 0 && c.written & CLOSED == 0
                && c.written == c.value + 1 && count(c.written) == count(c.value) + 1,
            result@ matches Err((pt, value, t)) ==> pt.loc() == self.loc()
                && pt.hist().get_value(t) == Some(value) && value & CLOSED != 0
                && final(view)@.contains(pt.hist().thread_view(t)),
    {
        proof { use_type_invariant(self); }
        let (mut current, Ghost(sample)) = self.read(Ordering::Acquire, Tracked(&mut *view));
        let ghost mut seen = sample;
        let tracked mut unit = initial_unit;
        loop
            invariant
                self.ready(*started, old(view)@),
                seen.0.loc() == self.loc(), seen.1 == current,
                seen.0.hist().get_value(seen.2) == Some(current),
                view@.contains(seen.0.hist().thread_view(seen.2)),
                view@.contains(old(view)@), self.token(unit, false),
        {
            if current & CLOSED != 0 {
                return (false, Ghost(Err(seen)), Tracked(unit));
            }
            assert(current & CLOSED == 0 ==> current < u64::MAX) by(bit_vector);
            proof { use_type_invariant(self); }
            let next = current + 1;
            let outcome;
            let ghost mut change = None;
            let tracked right;
            open_atomic_invariant!(self.inv.borrow().inner() => s => {
                let ghost prior = s.0;
                let ghost before = view@;

                let (cas, Ghost(update)) = self.word.compare_exchange_weak(
                    current, next, Ordering::AcqRel, Ordering::Acquire, Tracked(&mut *view), Tracked(&mut s.0),
                );
                outcome = cas;
                proof {
                    if cas.is_ok() {
                        self.later(*started, old(view)@, before);
                        let t = update.load_timestamp;
                        s.1.1.1.agree(started);
                        prior.get_timestamp_loc(self.inv@.constant().0, before);
                        assert(prior.hist().get(t).is_some());
                        assert(started@.unwrap() <= t);
                        assert(chain(prior.hist(), started@.unwrap(), s.1.0@));
                        if t < s.1.0@ { assert(prior.hist().get(t + 1).is_some()); }
                        assert(t == s.1.0@);
                        right = exchange(&mut s.1.1.0, unit, current, true);
                        append(prior.hist(), started@.unwrap(), s.1.0@, t, next, update.store_message_view);
                        s.1.0 = Ghost(t + 1);
                        change = Some(Write { prior, next: s.0, before, after: view@, value: current, written: next, update });
                    } else {
                        seen = (prior, cas.unwrap_err(), update.load_timestamp);
                        right = unit;
                    }
                }
            });
            match outcome {
                Ok(_) => return (true, Ghost(Ok(change.unwrap())), Tracked(right)),
                Err(now) => { current = now; proof { unit = right; } }
            }
        }
    }


    proof fn record(tracked &self, tracked s: &mut State, tracked started: &Started,
        c: Write, tracked unit: Option<Credit>) -> (tracked out: Option<Credit>)
        requires
            Offers::inv(self.inv@.constant(), (c.prior, old(s).1)), old(s).0 == c.next,
            self.ready(*started, c.before),
            update_success(c.prior, c.next, c.before, c.after, c.value, c.written, Ordering::SeqCst, c.update),
            c.update.success_order == Ordering::SeqCst,
            match unit {
                Some(token) => self.token(token, true) && c.written == u64_specs::wrapping_sub(c.value, 1),
                None => c.written == c.value | CLOSED,
            },
        ensures
            Offers::inv(self.inv@.constant(), *final(s)),
            self.changed(c, Ordering::SeqCst, started@.unwrap()),
            unit.is_none() ==> count(c.written) == count(c.value),
            unit.is_some() ==> c.written == c.value - 1 && count(c.written) + 1 == count(c.value)
                && c.written & CLOSED == c.value & CLOSED
                && out.is_some() && self.token(out.unwrap(), false),
    {
        use_type_invariant(self);
        let t = c.update.load_timestamp;
        s.1.1.1.agree(started);
        c.prior.get_timestamp_loc(self.inv@.constant().0, c.before);
        assert(c.prior.hist().get(t).is_some());
        assert(started@.unwrap() <= t);
        assert(chain(c.prior.hist(), started@.unwrap(), s.1.0@));
        if t < s.1.0@ { assert(c.prior.hist().get(t + 1).is_some()); }
        assert(t == s.1.0@);
        let value = c.value;
        let tracked right = if unit.is_none() {
            assert((value | CLOSED) & MASK == value & MASK && (value | CLOSED) & CLOSED != 0) by(bit_vector);
            None
        } else {
            Some(exchange(&mut s.1.1.0, unit.tracked_unwrap(), value, false))
        };
        append(c.prior.hist(), started@.unwrap(), s.1.0@, t, c.written, c.update.store_message_view);
        s.1.0 = Ghost(t + 1);
        right
    }

    #[inline]
    pub fn close(&self, Tracked(started): Tracked<&Started>, Tracked(view): Tracked<&mut ViewSeen>)
        -> ((previous, step): (u64, Ghost<Write>))
        requires self.ready(*started, old(view)@),
        ensures
            self.changed(step@, Ordering::SeqCst, started@.unwrap()), previous == step@.value,
            step@.before == old(view)@, step@.after == final(view)@, final(view)@.contains(old(view)@),
            step@.written == previous | CLOSED && count(step@.written) == count(previous),
    {
        proof { use_type_invariant(self); }
        let previous;
        let ghost step;
        open_atomic_invariant!(self.inv.borrow().inner() => s => {
            let ghost prior = s.0;
            let ghost before = view@;
            let (value, Ghost(update)) = self.word.fetch_or(CLOSED, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut s.0));
            previous = value;
            proof {
                step = Write { prior, next: s.0, before, after: view@, value, written: value | CLOSED, update };
                self.record(&mut s, started, step, None);
            }
        });
        (previous, Ghost(step))
    }

    #[inline]
    pub fn leave(&self, Tracked(started): Tracked<&Started>, Tracked(unit): Tracked<Credit>,
        Tracked(view): Tracked<&mut ViewSeen>)
        -> ((previous, step, right): (u64, Ghost<Write>, Tracked<Credit>))
        requires self.ready(*started, old(view)@), self.token(unit, true)
        ensures
            self.changed(step@, Ordering::SeqCst, started@.unwrap()), previous == step@.value,
            step@.before == old(view)@, step@.after == final(view)@, final(view)@.contains(old(view)@),
            step@.written == previous - 1 && count(step@.written) + 1 == count(previous)
                && step@.written & CLOSED == previous & CLOSED && self.token(right@, false),
    {
        proof { use_type_invariant(self); }
        let previous;
        let ghost step;
        let tracked right;
        open_atomic_invariant!(self.inv.borrow().inner() => s => {
            let ghost prior = s.0;
            let ghost before = view@;
            let (value, Ghost(update)) = self.word.fetch_sub_wrapping(1, Ordering::SeqCst, Tracked(&mut *view), Tracked(&mut s.0));
            previous = value;
            proof {
                step = Write { prior, next: s.0, before, after: view@, value, written: u64_specs::wrapping_sub(value, 1), update };
                right = self.record(&mut s, started, step, Some(unit)).tracked_unwrap();
            }
        });
        (previous, Ghost(step), Tracked(right))
    }
}
} // verus!
