// verus: proven
//! A reusable reader count backed by one acquire-release atomic.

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
use super::trusted::gate_model::{Activation, ReaderLease, Reopened, carries_floor};

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};

use super::CLOSED;
#[cfg(verus_keep_ghost)]
use super::trusted::wrapping_sub;
use super::trusted::{Admission, GateModel};
#[cfg(verus_keep_ghost)]
use super::word::MAX_READERS;

verus! {

type Key = (CellId, InstanceId, nat);
type Contents = (AtomicPointsTo<u64>, GateModel::state);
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
    pub(super) bank: u32,
    #[allow(dead_code, reason = "verification tracks the guard's acquired incarnation")]
    admission: Tracked<Option<Admission>>,
}

impl BankReader<'_> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.gate.wf()
        &&& self.admission@.is_some()
        &&& self.admission@.unwrap().lease.instance_id() == self.gate.id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.gate.namespace()
    }

    pub closed spec fn bank_id(&self) -> u32 {
        self.bank
    }

    pub closed spec fn identity(&self) -> InstanceId {
        self.gate.id()
    }

    pub closed spec fn floor(&self) -> Option<ThreadView> {
        self.admission@.unwrap().floor
    }
}

struct GatePred;

impl InvariantPredicate<Key, Contents> for GatePred {
    closed spec fn inv(key: Key, held: Contents) -> bool {
        let time = last_of(held.0, key.2);
        &&& held.0.loc() == key.0
        &&& held.1.instance_id() == key.1
        &&& contiguous(held.0.hist(), key.2, time)
        &&& held.0.hist().value(time) == held.1.value().word()
        &&& held.1.value().floor.is_some() ==> held.0.hist().thread_view(time).contains(
            held.1.value().floor.unwrap(),
        )
    }
}

broadcast use group_view_history;

impl BankGate {
    pub closed spec fn wf(&self) -> bool {
        &&& self.invariant@.constant().0 == self.atomic.loc()
        &&& self.invariant@.constant().1 == self.instance@.id()
    }

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub closed spec fn id(&self) -> InstanceId {
        self.instance@.id()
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
        with Ghost(ns): Ghost<int> -> activation: Tracked<Option<Activation>>
        ensures
            gate.wf(), gate.namespace() == ns,
            activation@.is_some() == !closed,
            activation@.is_some() ==> activation@.unwrap().instance_id() == gate.id()
                && activation@.unwrap().value() == (0nat, false),

    )]
    pub(super) fn new(closed: bool) -> Self {
        proof_decl! { let tracked activation; }
        let gate = verus_exec_expr! {{
            let value = if closed { CLOSED } else { 0 };
            let (atomic, Tracked(pt), Tracked(view), Ghost(timestamp)) = PAtomicWeakU64::new(value);
            let tracked (Tracked(instance), Tracked(state), _, Tracked(ticket), _) =
                GateModel::Instance::initialize(closed);
            let ghost key: Key = (atomic.loc(), instance.id(), timestamp);
            proof {
                assert forall|t: nat| #[trigger] pt.hist().contains_timestamp(t)
                    <==> timestamp <= t <= timestamp by {}
                assert(pt.hist().get(timestamp) == Some((value, view@)));
                last_is_unique(pt, timestamp, timestamp);
            }
            let tracked invariant = Inv::new(key, (pt, state), ns);
            proof { activation = ticket; }
            Self { atomic, instance: Tracked(instance), invariant: Tracked(invariant) }
        }};
        proof_with! { |= Tracked(activation) }
        gate
    }

    #[inline]
    #[verus_spec(word =>
        with Tracked(vs): Tracked<&mut ViewSeen>
        requires self.wf(),
        ensures final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn load(&self) -> u64 {
        verus_exec_expr! {{
            let word;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (pt, _) = &content;
                let (value, _) = self.atomic.load(Ordering::Acquire, Tracked(vs), Tracked(pt));
                word = value;
            });
            word
        }}
    }

    #[inline]
    #[verus_spec(out =>
        with Tracked(vs): Tracked<&mut ViewSeen>
        requires self.wf(), expected < MAX_READERS,
        ensures
            final(vs)@.contains(old(vs)@),
            out.is_ok() ==> out->Ok_0.wf()
                && out->Ok_0.bank_id() == bank
                && out->Ok_0.identity() == self.id()
                && out->Ok_0.namespace() == self.namespace(),
            out.is_ok() && out->Ok_0.floor().is_some() ==> final(vs)@.contains(out->Ok_0.floor().unwrap()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_enter(&self, expected: u64, bank: u32) -> Result<BankReader<'_>, u64> {
        verus_exec_expr! {{
            let result;
            let tracked mut lease = None;
            let next = expected + 1;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, mut state) = content;
                let ghost prior = pt;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (out, Ghost(step)) = self.atomic.compare_exchange(
                    expected, next, Ordering::AcqRel, Ordering::Acquire, Tracked(vs), Tracked(&mut pt),
                );
                result = out;
                proof {
                    if out.is_ok() {
                        advance(prior, pt, first, last, expected, next, step);
                        last_is_unique(pt, first, last + 1);
                        let floor = state.value().floor;
                        carries_floor(step, floor);
                        if let Some(view) = floor {
                            ThreadView::contains_trans(vs@, step.store_message_view, view);
                        }
                        assert(!state.value().closed);
                        let tracked token = self.instance.borrow().enter(state.value().generation, &mut state);
                        lease = Some(Admission { lease: token, floor });
                    }
                    content = (pt, state);
                }
            });
            match result {
                Ok(_) => Ok(BankReader { gate: self, bank, admission: Tracked(lease) }),
                Err(actual) => Err(actual),
            }
        }}
    }

    #[inline]
    #[verus_spec(result =>
        with Tracked(vs): Tracked<&mut ViewSeen> -> reopened: Tracked<Option<Reopened>>
        requires self.wf(),
        ensures
            final(vs)@.contains(old(vs)@),
            result.is_ok() == reopened@.is_some(),
            reopened@.is_some() ==> reopened@.unwrap().activation.instance_id() == self.id()
                && !reopened@.unwrap().activation.value().1,
            reopened@.is_some() && reopened@.unwrap().floor.is_some() ==>
                final(vs)@.contains(reopened@.unwrap().floor.unwrap()),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn try_reopen(&self) -> Result<u64, u64> {
        proof_decl! { let tracked mut reopened = None; }
        let result = verus_exec_expr! {{
            let result;
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, mut state) = content;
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
                        last_is_unique(pt, first, last + 1);
                        self.instance.borrow().state_count_in_range(&state);
                        assert(state.value().closed);
                        assert(state.value().count == 0);
                        let floor = state.value().floor;
                        carries_floor(step, floor);
                        if let Some(view) = floor {
                            ThreadView::contains_trans(vs@, step.store_message_view, view);
                        }
                        let tracked activation = self.instance.borrow().reopen(
                            state.value().generation, &mut state,
                        );
                        reopened = Some(Reopened { activation, floor });
                    }
                    content = (pt, state);
                }
            });
            result
        }};
        proof_with! { |= Tracked(reopened) }
        result
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(activation): Tracked<Activation>
        requires self.wf(), activation.instance_id() == self.id(),
        ensures final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    pub(super) fn close(&self) {
        verus_exec_expr! {{
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, mut state) = content;
                let ghost prior = pt;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (_prior_word, Ghost(step)) = self.atomic.fetch_or(
                    CLOSED, Ordering::AcqRel, Tracked(vs), Tracked(&mut pt),
                );
                proof {
                    advance(prior, pt, first, last, _prior_word, _prior_word | CLOSED, step);
                    last_is_unique(pt, first, last + 1);
                    self.instance.borrow().state_count_in_range(&state);
                    let old = state.value();
                    let count = old.count as u64;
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
                    self.instance.borrow().close(activation.value(), vs@, &mut state, activation);
                    content = (pt, state);
                }
            });
        }}
    }

    #[inline]
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>, Tracked(lease): Tracked<ReaderLease>
        requires self.wf(), lease.instance_id() == self.id(),
        ensures final(vs)@.contains(old(vs)@),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    fn leave(&self) {
        verus_exec_expr! {{
            open_atomic_invariant!(self.invariant.borrow().inner() => content => {
                let tracked (mut pt, mut state) = content;
                let ghost prior = pt;
                let ghost first = self.invariant@.constant().2;
                let ghost last = last_of(pt, first);
                let (_prior_word, Ghost(step)) = self.atomic.fetch_sub_wrapping(
                    1, Ordering::AcqRel, Tracked(vs), Tracked(&mut pt),
                );
                proof {
                    let generation = lease.element();
                    self.instance.borrow().live_reader(generation, &state, &lease);
                    self.instance.borrow().state_count_in_range(&state);
                    assert(state.value().count > 0);
                    let reduced = wrapping_sub(_prior_word, 1);
                    advance(prior, pt, first, last, _prior_word, reduced, step);
                    last_is_unique(pt, first, last + 1);
                    assert(_prior_word > 0);
                    assert(reduced == _prior_word - 1);
                    carries_floor(step, state.value().floor);
                    self.instance.borrow().leave(generation, &mut state, lease);
                    content = (pt, state);
                }
            });
        }}
    }
}

#[verus_verify]
impl BankReader<'_> {
    #[verus_spec(
        with Tracked(vs): Tracked<&mut ViewSeen>
        requires old(self).wf(),
        ensures final(vs)@.contains(old(vs)@),
        opens_invariants [old(self).namespace()]
        no_unwind
    )]
    pub(super) fn leave_now(&mut self) {
        proof_decl! { let tracked admission = self.admission.borrow_mut().tracked_take(); }
        proof_with! { Tracked(vs), Tracked(admission.lease) }
        self.gate.leave();
    }
}
