// verus: proven
//! A reusable reader count backed by one acquire-release atomic.

use core::sync::atomic::Ordering;

use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::open_atomic_invariant;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::tokens::InstanceId;

#[cfg(verus_keep_ghost)]
use crate::pool::trusted::history::{advance, contiguous, last_is_unique, last_of};

#[cfg(verus_keep_ghost)]
use super::trusted::gate_model::{
    Activation, Closure, Departure, GateRefusal, Opening, ReaderLease, Reopened, Reopening, Sealed,
    acquired, carries_floor,
};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

use super::CLOSED;
#[cfg(verus_keep_ghost)]
use super::banks::counts::Ledger;
#[cfg(verus_keep_ghost)]
use super::trusted::refs_history::CountObservation;
#[cfg(verus_keep_ghost)]
use super::trusted::tags::{FrozenObservation, ReadGuard};
#[cfg(verus_keep_ghost)]
use super::trusted::wrapping_sub;
use super::trusted::{
    Admission, CountLog, CountWrites, GateModel, MarkObservation, discard_released,
};
#[cfg(verus_keep_ghost)]
use super::word::MAX_READERS;

mod guard_drop;
#[cfg(verus_keep_ghost)]
mod proof;
#[cfg(verus_keep_ghost)]
pub(super) use proof::verus::traffic;

verus! {

pub(super) type HeadIdentity = (CellId, InstanceId, u32);
type Key = (CellId, InstanceId, nat, HeadIdentity, InstanceId, AtomicPointsTo<u64>, bool, Option<(InstanceId, u32)>);
type Contents = (AtomicPointsTo<u64>, (GateModel::state, (Option<MarkObservation>, (CountLog, (CountWrites, Option<super::trusted::GateGrant>)))));
type Inv = ObjectiveInvariant<Key, Contents, GatePred>;

pub(super) struct BankGate {
    atomic: PAtomicWeakU64,
    #[allow(dead_code, reason = "bank incarnation state is used only in proofs")]
    instance: Tracked<GateModel::Instance>,
    #[allow(dead_code, reason = "atomic ownership is used only in proofs")]
    invariant: Tracked<Inv>,
}

pub(super) struct BankReader<'a> {
    gate: &'a BankGate,
    #[allow(dead_code, reason = "verification tracks the guard's acquired incarnation")]
    admission: Tracked<Option<Admission>>,
}

impl BankReader<'_> {
    pub(super) closed spec fn initial_visit(&self) -> Option<nat> {
        if self.gate.reserved() { Some(self.gate.first()) } else { None }
    }

    pub(super) closed spec fn released(&self) -> bool {
        self.admission@.is_none()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.gate.wf()
        &&& self.admission@.is_some()
        &&& self.admission@.unwrap().lease.instance_id() == self.gate.id()
        &&& self.prior_retirement().is_some() == self.retired().is_some()
        &&& self.retired().is_some() ==> {
            let seal = self.retired().unwrap();
            &&& seal.matches_head(self.head_identity())
            &&& seal.mark().retirement.is_some()
            &&& Some(seal.mark().retirement.unwrap().1) == self.prior_retirement()
        }
    }

    pub closed spec fn namespace(&self) -> int {
        self.gate.namespace()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.gate.loc()
    }

    pub closed spec fn bank_id(&self) -> u32 {
        self.head_identity().2
    }

    pub(super) closed spec fn head_identity(&self) -> HeadIdentity {
        self.gate.head_identity()
    }

    pub closed spec fn identity(&self) -> InstanceId {
        self.gate.id()
    }

    pub(super) closed spec fn generation(&self) -> nat {
        self.admission@.unwrap().lease.element().0
    }

    pub(super) proof fn lease(tracked &self) -> (tracked token: &ReaderLease)
        requires self.wf(),
        ensures
            token.instance_id() == self.identity(),
            token.element().0 == self.generation(),
            token.element().1 == self.prior_retirement(),
    {
        &self.admission.borrow().tracked_borrow().lease
    }

    pub(super) proof fn read_guard(tracked &self) -> (tracked guard: ReadGuard<'_>)
        requires self.wf(),
        ensures
            guard.lease.instance_id() == self.identity(),
            guard.lease.element() == (self.generation(), self.prior_retirement()),
            *guard.retired == self.retired(),
            guard.bank == self.bank_id(),
            guard.bank == self.head_identity().2,
            guard.retired.is_some() == guard.lease.element().1.is_some(),
            guard.retired.is_some() ==> {
                let seal = guard.retired.unwrap();
                &&& seal.matches_head(self.head_identity())
                &&& Some(seal.mark().retirement.unwrap().1) == guard.lease.element().1
            },
    {
        ReadGuard {
            lease: self.lease(),
            retired: &self.admission.borrow().tracked_borrow().retired,
            bank: self.bank_id(),
        }
    }

    pub(super) closed spec fn prior_retirement(&self) -> Option<nat> {
        self.admission@.unwrap().lease.element().1
    }

    pub(super) closed spec fn retired(&self) -> Option<FrozenObservation> {
        self.admission@.unwrap().retired
    }

    pub closed spec fn floor(&self) -> Option<ThreadView> {
        self.admission@.unwrap().floor
    }
}

/// Every write since an active gate's opening is an open count.
/// Readers may enter or leave while publication of the selector stalls.
spec fn open_counts(history: AtomicHistory<u64>, opening: Opening, first: nat, last: nat) -> bool {
    forall|t: nat| first <= t <= last && (opening.is_none() || opening.unwrap().1 <= t)
        ==> #[trigger] history.value(t) < CLOSED
}

proof fn reader_change(before: AtomicPointsTo<u64>, after: AtomicPointsTo<u64>,
    opening: Opening, first: nat, last: nat, step: UpdateData)
    requires
        contiguous(before.hist(), first, last),
        open_counts(before.hist(), opening, first, last),
        store_insert_history(before, after, after.hist().value(last + 1), last + 1, step.store_message_view),
        after.hist().value(last + 1) < CLOSED,
    ensures open_counts(after.hist(), opening, first, last + 1),
{
    assert forall|t: nat| first <= t <= last+1 && (opening.is_none() || opening.unwrap().1 <= t)
        implies #[trigger] after.hist().value(t) < CLOSED by {
        if t <= last {
            assert(before.hist().contains_timestamp(t));
            assert(after.hist().value(t) == before.hist().value(t));
        }
    }
}

struct GatePred;

impl InvariantPredicate<Key, Contents> for GatePred {
    closed spec fn inv(key: Key, held: Contents) -> bool {
        let (pt, (state, (retired, (log, (writes, paid))))) = held;
        let time = last_of(pt, key.2);
        let floor = state.value().floor;
        &&& log.id() == key.4 && writes.instance_id() == key.4
        &&& writes.value() == pt.hist().0
        &&& pt.loc() == key.0
        &&& state.instance_id() == key.1
        &&& state.value().last == time
        &&& !key.6 ==> {
            &&& key.7.is_some()
            &&& paid.is_some() ==> paid.unwrap().instance_id() == key.7.unwrap().0
            &&& time + state.value().count + (if state.value().closed { 0nat } else { 1nat })
                <= key.2 + 1 + 2 * traffic::budget(paid)
        }
        &&& !state.value().closed ==> open_counts(pt.hist(), state.value().opening, key.2, time)
        &&& traffic::physical(pt.hist(), key.2, time)
        &&& pt.hist().value(key.2) == key.5.hist().value(key.2)
        &&& state.value().pristine ==> key.6
        &&& key.6 ==> {
            &&& !state.value().closed
            &&& if state.value().pristine {
                time == key.2 && state.value().count == 0
            } else {
                (time == key.2 + 1 && state.value().count == 1)
                    || (time == key.2 + 2 && state.value().count == 0)
            }
        }
        &&& pt.hist().value(time) == state.value().word()
        &&& floor.is_some() ==> pt.hist().thread_view(time).contains(floor.unwrap())
        &&& retired.is_some() == state.value().retired.is_some()
        &&& retired.is_some() ==> {
            let seal = FrozenObservation { stamp: retired.unwrap(), point: state.value().sealed_point.unwrap() };
            &&& state.value().sealed_point.is_some()
            &&& seal.matches_head(key.3)
            &&& seal.mark().retirement.is_some()
            &&& Some(seal.mark().retirement.unwrap().1) == state.value().retired
            &&& floor.is_some()
            &&& seal.seen(floor.unwrap())
        }
    }
}

broadcast use group_view_history;

proof fn contiguous_is_max<T>(history: AtomicHistory<T>, first: nat, last: nat)
    requires contiguous(history, first, last),
    ensures history.is_max_timestamp(last),
{
    assert(history.contains_timestamp(last));
    assert forall|ts: nat| #[trigger] history.contains_timestamp(ts) implies ts <= last by {
        assert(first <= ts <= last);
    }
}

impl BankGate {
    pub closed spec fn wf(&self) -> bool {
        let key = self.invariant@.constant();
        &&& key.0 == self.atomic.loc()
        &&& key.1 == self.instance@.id()
        &&& key.0 == self.instance@.counter()
        &&& key.5.loc() == key.0
        &&& key.7.is_some() == !key.6
        &&& traffic::physical(key.5.hist(), key.2, key.2)
        &&& key.5.hist().value(key.2) == if key.3.2 == 0 { 0u64 } else { CLOSED }
    }

    pub(super) closed spec fn reserved(&self) -> bool { self.invariant@.constant().6 }

    pub(super) closed spec fn catalog(&self) -> Option<(InstanceId, u32)> {
        self.invariant@.constant().7
    }

    pub(super) open spec fn first_reader(&self, token: GateModel::startup) -> bool {
        self.reserved() && token.instance_id() == self.id() && token.value()
    }

    pub(super) closed spec fn first(&self) -> nat { self.invariant@.constant().2 }

    pub(super) closed spec fn origin(&self) -> AtomicPointsTo<u64> { self.invariant@.constant().5 }

    pub(super) proof fn initial_open(&self)
        requires self.wf(), self.head_identity().2 == 0,
        ensures self.origin().loc() == self.loc(),
            traffic::physical(self.origin().hist(), self.first(), self.first()),
            self.origin().hist().value(self.first()) == 0,
    {}

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub(super) closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub(super) closed spec fn head_identity(&self) -> HeadIdentity {
        self.invariant@.constant().3
    }

    pub(super) closed spec fn count_id(&self) -> InstanceId {
        self.invariant@.constant().4
    }

    pub closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
    }

    /// Tie a closed load (or failed comparison) to this physical
    /// counter. Any activation still held by the selector must have
    /// opened strictly after this closed message.
    pub(super) proof fn closed_read(tracked &self, tracked observed: &CountObservation,
        tracked ledger: &mut Ledger, tracked credit: OpenInvariantCredit) -> (tracked sealed: Sealed)
        requires self.wf(), observed.witnessed(self.count_id(), self.loc()), observed.count() & CLOSED != 0,
        ensures sealed.instance_id() == self.id(), sealed.element() == (observed.at(), self.loc()),
            *final(ledger) == (Ledger { closed: old(ledger).closed + 1, ..*old(ledger) }),
        opens_invariants [self.namespace()]
    {
        let tracked seen;
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().inner() => held => {
            let tracked (pt, (state, (_, (log, (writes, _))))) = &held;
            log.recall(observed.receipt.element(), writes, &observed.receipt);
            let time = observed.at();
            assert(pt.hist().contains_timestamp(time));
            assert(pt.hist().value(time) == observed.count());
            let value = observed.count();
            assert(value >= CLOSED) by (bit_vector) requires value & CLOSED != 0,;
            seen = self.instance.borrow().observe_closed(time, state);
        });
        ledger.closed = ledger.closed + 1;
        seen
    }

    pub(super) proof fn model(tracked &self) -> (tracked model: GateModel::Instance)
        ensures model.id() == self.id(),
    {
        self.instance.borrow().clone()
    }

}

} // verus!

#[verus_verify]
impl BankGate {
    #[verus_spec(gate =>
        with Ghost(ns): Ghost<int>, Ghost(head): Ghost<HeadIdentity>, Ghost(reserve): Ghost<bool>,
            Ghost(source): Ghost<Option<(InstanceId, u32)>>
            -> activation: Tracked<(Option<Activation>, GateModel::startup)>
        requires closed == (head.2 != 0), reserve ==> !closed, source.is_none() == reserve,
        ensures
            gate.wf(), gate.namespace() == ns, gate.head_identity() == head,
            gate.reserved() == reserve, gate.catalog() == source, reserve ==> gate.first_reader(activation@.1),
            activation@.0.is_some() == !closed,
            activation@.0.is_some() ==> activation@.0.unwrap().instance_id() == gate.id()
                && activation@.0.unwrap().value() == (0nat, false, None),

    )]
    pub(super) fn new(closed: bool) -> Self {
        proof_decl! { let tracked activation; }
        let gate = verus_exec_expr! {{
            let value = if closed { CLOSED } else { 0 };
            let (atomic, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU64::new(value);
            let tracked (Tracked(instance), Tracked(state), _, Tracked(ticket), _, _, Tracked(startup)) =
                GateModel::Instance::initialize(closed, reserve, timestamp, atomic.loc());
            let tracked (Tracked(log), Tracked(writes), _) = CountLog::initialize(timestamp, view@, value);
            let ghost key: Key = (atomic.loc(), instance.id(), timestamp, head, log.id(), pt, reserve, source);
            proof {
                assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t)
                    <==> timestamp <= t <= timestamp by {}
                assert(pt.hist().get(timestamp) == Some((value, view@)));
                assert(pt.hist().0 =~= writes.value());
                last_is_unique(pt, timestamp, timestamp);
            }
            let tracked invariant = Inv::new(key, (pt, (state, (None, (log, (writes, None))))), ns);
            proof { activation = (ticket, startup); }
            Self { atomic, instance: Tracked(instance), invariant: Tracked(invariant) }
        }};
        proof_with! { |= Tracked(activation) }
        gate
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(start): Tracked<Option<&GateModel::startup>>
            -> observed: Tracked<CountObservation>
        requires self.wf(), start.is_some() ==> self.first_reader(*start.unwrap()),
        ensures final(vs)@.contains(old(vs)@),
            start.is_some() ==> word == 0 && observed@.at() == self.first(),
            observed@.witnessed(self.count_id(), self.loc()),
            traffic::physical(observed@.point.hist(), self.first(), last_of(observed@.point, self.first())),
            observed@.point.hist().value(self.first()) == self.origin().hist().value(self.first()),
            observed@.count() == word, observed@.view == final(vs)@,
            observed@.point.get_timestamp(old(vs)@).is_some() ==>
                observed@.point.get_timestamp(old(vs)@).unwrap() <= observed@.at(),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u64 {
        proof_decl! { let tracked observation; }
        let loaded = verus_exec_expr! {{
            let word;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (pt, (state, (_, (log, (writes, _))))) = &content;
                let (value, Ghost(event)) = self.atomic.load(Ordering::Acquire, Tracked(vs), Tracked(pt));
                word = value;
                proof {
                    if start.is_some() {
                        self.instance.borrow().before_first_reader(state, start.tracked_unwrap());
                        assert(pt.hist().contains_timestamp(event.timestamp));
                    }
                    let tracked receipt = log.observe(event.timestamp, value, event.message_view, writes);
                    observation = CountObservation { receipt, point: *pt, view: vs@ };
                }
            });
            word
        }};
        proof_with! { |= Tracked(observation) }
        loaded
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(previous): Tracked<&CountObservation>,
            Tracked(start): Tracked<Option<GateModel::startup>>, Tracked(held): Tracked<Option<&ReaderLease>>,
            Tracked(ledger): Tracked<&mut Ledger>,
            Tracked(catalog): Tracked<Option<&super::trusted::SlotActorCatalog>>,
            Tracked(ticket): Tracked<Option<super::trusted::GateGrant>>
            -> refusal: Tracked<(Option<GateRefusal>, Option<CountObservation>, Ghost<Option<traffic::Entry>>, Option<super::trusted::GateGrant>)>
        requires self.wf(), expected < MAX_READERS, previous.count() == expected,
            old(ledger).rows.len() == 2, old(ledger).arrivals.1.is_none(), self.head_identity().2 < 2,
            (start.is_some() || held.is_some()) == self.reserved(),
            ticket.is_some() == !self.reserved(), catalog.is_some() == !self.reserved(),
            catalog.is_some() ==> self.catalog() == Some((catalog.unwrap().id(), catalog.unwrap().capacity())),
            ticket.is_some() ==> ticket.unwrap().count() == 1 && ticket.unwrap().instance_id() == self.catalog().unwrap().0,
            start.is_some() ==> self.first_reader(start.unwrap()) && expected == 0 && held.is_none(),
            held.is_some() ==> held.unwrap().instance_id() == self.id() && expected == 0,
            previous.witnessed(self.count_id(), self.loc()), previous.view == old(vs)@,
        ensures
            final(vs)@.contains(old(vs)@),
            start.is_some() ==> {
                let (before, after, step, _, _) = refusal@.2@.unwrap();
                &&& out.is_ok() && out.unwrap().initial_visit() == Some(self.first())
                &&& step.load_timestamp == self.first()
                &&& traffic::physical(after.hist(), self.first(), self.first() + 1)
                &&& after.hist().value(self.first()) == 0 && after.hist().value(self.first() + 1) == 1
                &&& before.hist().get(self.first()) == after.hist().get(self.first())
            },
            final(ledger).closed == old(ledger).closed,
            out.is_ok() ==> old(ledger).wins(refusal@.2@.unwrap(), *final(ledger)),
            out.is_ok() ==> refusal@.2@.unwrap().3 == old(vs)@ && refusal@.2@.unwrap().4 == final(vs)@,
            held.is_some() ==> out == Err(1u64) && refusal@.1.unwrap().at() == self.first() + 1,
            out.is_ok() == refusal@.0.is_none(),
            out.is_ok() == refusal@.2@.is_some(),
            out.is_ok() ==> traffic::entered(refusal@.2@.unwrap(), self.loc()),
            out is Err ==> refusal@.0.unwrap().word == out->Err_0
                && out->Err_0 != expected
                && refusal@.0.unwrap().during(self.loc(), old(vs)@, final(vs)@),
            out is Err ==> {
                let next = refusal@.1.unwrap();
                &&& refusal@.1.is_some()
                &&& next.witnessed(self.count_id(), self.loc())
                &&& traffic::physical(next.point.hist(), self.first(), last_of(next.point, self.first()))
                &&& next.point.hist().value(self.first()) == self.origin().hist().value(self.first())
                &&& next.count() == out->Err_0 && next.view == final(vs)@
                &&& previous.at() < next.at()
                &&& next.point.hist().get(previous.at()) == Some((previous.count(), previous.message()))
                &&& next.at() == refusal@.0.unwrap().event.load_timestamp
                &&& refusal@.3 == ticket
                &&& !self.reserved() ==> {
                    let payment = refusal@.0.unwrap().payment;
                    &&& payment.is_some() && payment.unwrap().bounded()
                    &&& next.at() <= self.first() + super::trusted::slot_actors::TransferCounts::gate_bound(
                        self.catalog().unwrap().1, payment.unwrap().entered)
                }
                &&& next.point == refusal@.0.unwrap().before
                &&& old(ledger).after(self.head_identity().2 as int, (*previous, next, refusal@.0.unwrap()), *final(ledger))
            },
            out.is_ok() ==> out->Ok_0.wf()
                && out->Ok_0.bank_id() == self.head_identity().2
                && out->Ok_0.identity() == self.id()
                && out->Ok_0.head_identity() == self.head_identity()
                && out->Ok_0.namespace() == self.namespace(),
            out.is_ok() && out->Ok_0.floor().is_some() ==> final(vs)@.contains(out->Ok_0.floor().unwrap()),
            out.is_ok() && out->Ok_0.retired().is_some() ==> out->Ok_0.retired().unwrap().seen(final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_enter(&self, expected: u64) -> Result<BankReader<'_>, u64> {
        proof_decl! { let tracked mut unspent = ticket; }
        proof_decl! { let tracked mut refusal = None; let tracked mut observation = None; let ghost mut entry = None; }
        let entered = verus_exec_expr! {{
            let result;
            let tracked mut lease = None;
            let next = expected + 1;
            let ghost invoked = vs@;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, (mut state, (retired, (log, (mut writes, mut paid))))) = content;
                let ghost prior = pt;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (out, Ghost(step)) = self.atomic.compare_exchange(
                    expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    if held.is_some() {
                        let tracked token = held.tracked_unwrap();
                        self.instance.borrow().live_reader(token.element(), &state, token);
                        assert(state.value().count == 1);
                        assert(last == first + 1);
                        assert(prior.hist().contains_timestamp(step.load_timestamp));
                        assert(out == Err(1u64));
                        assert(step.load_timestamp == first + 1);
                    }
                    if start.is_some() {
                        let tracked mut ticket = start.tracked_unwrap();
                        self.instance.borrow().before_first_reader(&state, &ticket);
                        assert(last == first);
                        assert(prior.hist().contains_timestamp(step.load_timestamp));
                        assert(out.is_ok());
                        self.instance.borrow().begin(&mut state, &mut ticket);
                    }
                    if out.is_ok() {
                        advance(prior, pt, first, last, expected, next, step);
                        log.append(last + 1, next, step.store_message_view, &mut writes);
                        last_is_unique(pt, first, last + 1);
                        traffic::append(prior, pt, first, last, step);
                        assert(prior.hist().value(first) == pt.hist().value(first));
                        contiguous_is_max(prior.hist(), first, last);
                        contiguous_is_max(pt.hist(), first, last + 1);
                        if unspent.is_some() {
                            paid = traffic::collect(paid, unspent.tracked_take());
                        }
                        ledger.enter((prior, pt, step, invoked, vs@));
                        entry = Some((prior, pt, step, invoked, vs@));
                        assert(traffic::entered(entry.unwrap(), self.loc())) by { reveal(traffic::entered); }
                        let floor = state.value().floor;
                        carries_floor(step, floor);
                        if let Some(view) = floor {
                            ThreadView::contains_trans(vs@, step.store_message_view, view);
                        }
                        assert(!state.value().closed);
                        reader_change(prior, pt, state.value().opening, first, last, step);
                        self.instance.borrow().open_retirement(&state);
                        let admission = (state.value().generation, state.value().previous_retirement);
                        let tracked token = self.instance.borrow().enter(admission, &mut state);
                        let tracked retired_head = match &retired {
                            Some(stamp) => Some(FrozenObservation {
                                stamp: stamp.clone(),
                                point: state.value().sealed_point.unwrap(),
                            }),
                            None => None,
                        };
                        if let Some(seal) = &retired_head {
                            seal.older_view(floor.unwrap(), vs@);
                        }
                        lease = Some(Admission { lease: token, floor, retired: retired_head });
                    } else {
                        ThreadView::contains_refl(invoked);
                        ThreadView::contains_refl(vs@);
                        log.recall(previous.receipt.element(), &writes, &previous.receipt);
                        let tracked receipt = log.observe(step.load_timestamp, result->Err_0, step.load_message_view, &writes);
                        let tracked next_read = CountObservation { receipt, point: prior, view: vs@ };
                        previous.advances_on_change(&next_read, &log, invoked);
                        let payment = if catalog.is_some() {
                            Some(traffic::account(*catalog.tracked_borrow(), &paid, first, last, step.load_timestamp))
                        } else { None };
                        let tracked lost = GateRefusal {
                            payment,
                            word: result->Err_0, before: prior, event: step, entered: invoked, exited: vs@,
                        };
                        ledger.record(self.head_identity().2 as int, (*previous, next_read, lost));
                        observation = Some(next_read);
                        refusal = Some(lost);
                    }
                    content = (pt, (state, (retired, (log, (writes, paid)))));
                }
            });
            match result {
                Ok(_) => Ok(BankReader { gate: self, admission: Tracked(lease) }),
                Err(actual) => Err(actual),
            }
        }};
        proof_with! { |= Tracked((refusal, observation, Ghost(entry), unspent)) }
        entered
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(ticket): Tracked<super::trusted::GateGrant>
            -> outcome: Tracked<(Option<Reopened>, Option<GateRefusal>)>
        requires self.wf(), !self.reserved(),
            ticket.instance_id() == self.catalog().unwrap().0, ticket.count() == 1,
        ensures
            final(vs)@.contains(old(vs)@),
            result.is_ok() == outcome@.0.is_some(),
            result.is_ok() == outcome@.1.is_none(),
            result is Err ==> outcome@.1.unwrap().word == result->Err_0
                && result->Err_0 != CLOSED
                && outcome@.1.unwrap().during(self.loc(), old(vs)@, final(vs)@),
            outcome@.0.is_some() ==> outcome@.0.unwrap().activation.instance_id() == self.id()
                && !outcome@.0.unwrap().activation.value().1
                && outcome@.0.unwrap().activation.value().2 == Some((outcome@.0.unwrap().step.after, outcome@.0.unwrap().step.event.load_timestamp + 1))
                && acquired(outcome@.0.unwrap().activation.value().2, final(vs)@)
                && outcome@.0.unwrap().step.generation == outcome@.0.unwrap().activation.value().0
                && outcome@.0.unwrap().step.during(self.loc(), old(vs)@, final(vs)@),
            outcome@.0.is_some() && outcome@.0.unwrap().floor.is_some() ==>
                final(vs)@.contains(outcome@.0.unwrap().floor.unwrap()),
            outcome@.0.is_some() && outcome@.0.unwrap().retired.is_some() ==>
                outcome@.0.unwrap().retired.unwrap().seen(final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_reopen(&self) -> Result<u64, u64> {
        proof_decl! { let tracked mut reopened = None; let tracked mut refusal = None; }
        let result = verus_exec_expr! {{
            let result;
            let ghost invoked = vs@;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, (mut state, (retired, (log, (mut writes, mut paid))))) = content;
                let ghost prior = pt;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (out, Ghost(step)) = self.atomic.compare_exchange(
                    CLOSED, 0, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    if out.is_ok() {
                        advance(prior, pt, first, last, CLOSED, 0u64, step);
                        log.append(last + 1, 0u64, step.store_message_view, &mut writes);
                        last_is_unique(pt, first, last + 1);
                        traffic::append(prior, pt, first, last, step);
                        assert(prior.hist().value(first) == pt.hist().value(first));
                        contiguous_is_max(prior.hist(), first, last);
                        contiguous_is_max(pt.hist(), first, last + 1);
                        ThreadView::contains_refl(invoked);
                        ThreadView::contains_refl(vs@);
                        self.instance.borrow().state_count_in_range(&state);
                        assert(state.value().closed);
                        assert(state.value().count == 0);
                        let floor = state.value().floor;
                        carries_floor(step, floor);
                        if let Some(view) = floor {
                            ThreadView::contains_trans(vs@, step.store_message_view, view);
                        }
                        paid = traffic::collect(paid, ticket);
                        let tracked activation = self.instance.borrow().reopen(
                            state.value().generation, pt, &mut state,
                        );
                        let tracked retired_head = match &retired {
                            Some(stamp) => Some(FrozenObservation {
                                stamp: stamp.clone(),
                                point: state.value().sealed_point.unwrap(),
                            }),
                            None => None,
                        };
                        if let Some(seal) = &retired_head {
                            seal.older_view(floor.unwrap(), vs@);
                        }
                        let opening = Reopening {
                            generation: activation.value().0, before: prior, after: pt, event: step,
                            entered: invoked, exited: vs@,
                        };
                        reopened = Some(Reopened { activation, floor, retired: retired_head, step: opening });
                    } else {
                        ThreadView::contains_refl(invoked);
                        ThreadView::contains_refl(vs@);
                        refusal = Some(GateRefusal {
                            payment: None,
                            word: result->Err_0, before: prior, event: step, entered: invoked, exited: vs@,
                        });
                    }
                    content = (pt, (state, (retired, (log, (writes, paid)))));
                }
            });
            result
        }};
        proof_with! { |= Tracked((reopened, refusal)) }
        result
    }

    #[allow(
        clippy::unused_unit,
        reason = "the receipt is attached to the tail expression"
    )]
    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(activation): Tracked<Activation>,
            Tracked(seal): Tracked<Option<FrozenObservation>> -> closure: Tracked<Closure>
        requires
            self.wf(), !self.reserved(),
            activation.instance_id() == self.id(),
            seal.is_some() == activation.value().1,
            seal.is_some() ==> seal.unwrap().matches_head(self.head_identity())
                && seal.unwrap().mark().retirement.is_some()
                && seal.unwrap().mark().retirement.unwrap().1 == activation.value().0
                && seal.unwrap().seen(old(vs)@),
        ensures
            final(vs)@.contains(old(vs)@),
            closure@.generation == activation.value().0,
            closure@.during(self.loc(), old(vs)@, final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn close(&self) {
        proof_decl! { let tracked closure; }
        verus_exec_expr! {{
            let ghost invoked = vs@;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, (mut state, (retired, (log, (mut writes, paid))))) = content;
                let ghost prior = pt;
                let ghost before = vs@;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (_prior_word, Ghost(step)) = self.atomic.fetch_or(
                    CLOSED, Ordering::AcqRel, Tracked(vs), Tracked(&mut pt),
                );
                proof {
                    advance(prior, pt, first, last, _prior_word, _prior_word | CLOSED, step);
                    log.append(last + 1, _prior_word | CLOSED, step.store_message_view, &mut writes);
                    last_is_unique(pt, first, last + 1);
                    self.instance.borrow().state_count_in_range(&state);
                    self.instance.borrow().closing_permit(activation.value(), &state, &activation);
                    let old = state.value();
                    let count = old.count as u64;
                    assert(_prior_word == count && count < CLOSED);
                    assert(_prior_word | CLOSED == count | CLOSED) by (bit_vector)
                        requires
                            CLOSED == 0x8000_0000_0000_0000,
                            _prior_word == count || _prior_word == (count + CLOSED) as u64,
                        ;
                    assert(count | CLOSED == (count + CLOSED) as u64) by (bit_vector)
                        requires
                            CLOSED == 0x8000_0000_0000_0000,
                            count < CLOSED,
                        ;
                    let tracked next_retired;
                    let sealed_point;
                    if activation.value().1 {
                        let tracked seal = seal.tracked_unwrap();
                        seal.older_view(before, vs@);
                        sealed_point = Some(seal.point);
                        next_retired = Some(seal.stamp);
                    } else {
                        if let Some(stamp) = &retired {
                            let floor = old.floor.unwrap();
                            let prior_seal = FrozenObservation { stamp: *stamp, point: old.sealed_point.unwrap() };
                            carries_floor(step, old.floor);
                            ThreadView::contains_trans(vs@, step.store_message_view, floor);
                            prior_seal.older_view(floor, vs@);
                        }
                        sealed_point = None;
                        next_retired = retired;
                    }
                    let generation = activation.value().0;
                    self.instance.borrow().close(activation.value(), vs@, sealed_point, &mut state, activation);
                    contiguous_is_max(prior.hist(), first, last);
                    contiguous_is_max(pt.hist(), first, last + 1);
                    ThreadView::contains_refl(invoked);
                    ThreadView::contains_refl(vs@);
                    assert((_prior_word | CLOSED) & CLOSED == CLOSED) by (bit_vector)
                        requires CLOSED == 0x8000_0000_0000_0000;
                    assert((_prior_word | CLOSED) >= CLOSED) by (bit_vector)
                        requires CLOSED == 0x8000_0000_0000_0000;
                    traffic::append(prior, pt, first, last, step);
                    assert(prior.hist().value(first) == pt.hist().value(first));
                    closure = Closure {
                        generation, before: prior, after: pt, event: step, entered: invoked, exited: vs@,
                    };
                    content = (pt, (state, (next_retired, (log, (writes, paid)))));
                }
            });
        }};
        proof_with! { |= Tracked(closure) }
        ()
    }

    #[allow(
        clippy::unused_unit,
        reason = "the receipt is attached to the tail expression"
    )]
    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<ReaderLease>
            -> departed: Tracked<Departure>
        requires self.wf(), lease.instance_id() == self.id(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.reserved() ==> departed@.event.load_timestamp == self.first() + 1,
            departed@.admission == lease.element(),
            departed@.during(self.loc(), old(vs)@, final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn leave(&self) {
        proof_decl! { let tracked departed; }
        verus_exec_expr! {{
            let ghost invoked = vs@;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, (mut state, (retired, (log, (mut writes, paid))))) = content;
                let ghost prior = pt;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (_prior_word, Ghost(step)) = self.atomic.fetch_sub_wrapping(
                    1, Ordering::AcqRel, Tracked(vs), Tracked(&mut pt),
                );
                proof {
                    let admission = lease.element();
                    self.instance.borrow().live_reader(admission, &state, &lease);
                    self.instance.borrow().state_count_in_range(&state);
                    assert(state.value().count > 0);
                    let reduced = wrapping_sub(_prior_word, 1);
                    advance(prior, pt, first, last, _prior_word, reduced, step);
                    log.append(last + 1, reduced, step.store_message_view, &mut writes);
                    last_is_unique(pt, first, last + 1);
                    assert(_prior_word > 0);
                    assert(_prior_word != CLOSED);
                    assert(reduced == _prior_word - 1);
                    traffic::append(prior, pt, first, last, step);
                    assert(prior.hist().value(first) == pt.hist().value(first));
                    carries_floor(step, state.value().floor);
                    contiguous_is_max(prior.hist(), first, last);
                    contiguous_is_max(pt.hist(), first, last + 1);
                    ThreadView::contains_refl(invoked);
                    ThreadView::contains_refl(vs@);
                    if !state.value().closed {
                        reader_change(prior, pt, state.value().opening, first, last, step);
                    }
                    self.instance.borrow().leave(admission, &mut state, lease);
                    departed = Departure {
                        admission, before: prior, after: pt, event: step, entered: invoked, exited: vs@,
                    };
                    content = (pt, (state, (retired, (log, (writes, paid)))));
                }
            });
        }};
        proof_with! { |= Tracked(departed) }
        ()
    }
}

#[verus_verify]
impl BankReader<'_> {
    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen> -> departed: Tracked<Departure>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            self.initial_visit().is_some() ==> departed@.event.load_timestamp == self.initial_visit().unwrap() + 1,
            departed@.admission == (self.generation(), self.prior_retirement()),
            departed@.during(self.loc(), old(vs)@, final(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn release(mut self) {
        proof_decl! { let tracked departed; }
        proof_with! { Tracked(vs) => Tracked(departed) }
        self.leave_now();
        proof_with! { |= Tracked(departed) }
        discard_released(self)
    }

    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen> -> departed: Tracked<Departure>
        requires old(self).wf(),
        ensures
            final(vs)@.contains(old(vs)@), final(self).released(),
            old(self).initial_visit().is_some() ==> departed@.event.load_timestamp == old(self).initial_visit().unwrap() + 1,
            departed@.admission == (old(self).generation(), old(self).prior_retirement()),
            departed@.during(old(self).loc(), old(vs)@, final(vs)@),
        opens_invariants [old(self).namespace()]
        no_unwind
    )]
    fn leave_now(&mut self) {
        proof_decl! {
            let tracked admission = self.admission.borrow_mut().tracked_take();
            let tracked departed;
        }
        proof_with! { |= Tracked(departed) }
        {
            proof_with! { Tracked(vs), Tracked(admission.lease) => Tracked(departed) }
            self.gate.leave()
        }
    }
}
