// verus: proven
//! Admission shared between the pool owner and its weak recyclers.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakBool};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicHistory, UpdateData, group_view_history};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;

verus! {

broadcast use group_view_history;

type GateKey = (CellId, Loc, nat);
type GateState = (AtomicPointsTo<bool>, GhostVarAuth<bool>);

struct GateInvariant;

impl InvariantPredicate<GateKey, GateState> for GateInvariant {
    open spec fn inv(key: GateKey, state: GateState) -> bool {
        &&& state.0.loc() == key.0
        &&& state.1.id() == key.1
        &&& exists|last: nat| #[trigger] history_through(state.0.hist(), key.2, last, state.1@)
    }
}

pub open spec fn history_through(history: AtomicHistory<bool>, first: nat, last: nat, closed: bool) -> bool {
    &&& first <= last
    &&& forall|ts: nat| #[trigger] history.contains_timestamp(ts) <==> first <= ts <= last
    &&& forall|ts: nat| history.contains_timestamp(ts) ==> #[trigger] history.value(ts)
        == (closed && ts == last)
}

proof fn reads_last(
    history: AtomicHistory<bool>,
    first: nat,
    last: nat,
    closed: bool,
    read: nat,
)
    requires
        history_through(history, first, last, closed),
        history.contains_timestamp(read),
        !history.contains_timestamp(read + 1),
    ensures read == last,
{

}

proof fn append_gate_write(
    history: AtomicHistory<bool>,
    first: nat,
    last: nat,
    new_value: bool,
    message: ThreadView,
)
    requires history_through(history, first, last, false),
    ensures history_through(history.insert(last + 1, new_value, message), first, last + 1, new_value),
{
    assert(!history.contains_timestamp(last + 1));
    let next = history.insert(last + 1, new_value, message);
    assert forall|ts: nat| #[trigger] next.contains_timestamp(ts) <==> first <= ts <= last + 1 by {
        assert(next.contains_timestamp(ts) == (ts == last + 1 || history.contains_timestamp(ts)));
    }
    assert forall|ts: nat| next.contains_timestamp(ts) implies #[trigger] next.value(ts)
        == (new_value && ts == last + 1) by {
        if ts == last + 1 {
            assert(next.index(ts) == (new_value, message));
        } else {
            assert(next.index(ts) == history.index(ts));
            assert(history.value(ts) == false);
        }
    }
}

pub(super) struct ReturnGate {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "the invariant is used only by proofs")]
    invariant: Tracked<ObjectiveInvariant<GateKey, GateState, GateInvariant>>,
}

impl ReturnGate {
    pub closed spec fn location(&self) -> CellId {
        self.atomic.loc()
    }

    pub closed spec fn namespace(&self) -> int {
        self.invariant@.namespace()
    }

    pub closed spec fn owner_id(&self) -> Loc {
        self.invariant@.constant().1
    }

    #[verifier::type_invariant]
    closed spec fn bound_to_location(&self) -> bool {
        self.invariant@.constant().0 == self.location()
    }
}

} // verus!

#[verus_spec(gate =>
    with Ghost(namespace): Ghost<int> -> right: Tracked<GhostVar<bool>>
    ensures gate.namespace() == namespace, right@.id() == gate.owner_id(), !right@@,
)]
pub(super) fn create() -> ReturnGate {
    let (gate, _right) = verus_exec_expr! {{
        let (atomic, Tracked(perm), Tracked(view), Ghost(first)) = PAtomicWeakBool::new(false);
        let tracked (authority, right) = GhostVarAuth::new(false);
        let ghost key = (atomic.loc(), authority.id(), first);
        proof {
            let history = perm.hist();
            assert(history.is_singleton(first, (false, view@)));
            assert forall|ts: nat| #[trigger] history.contains_timestamp(ts) <==> ts == first by {
                assert(history.contains_timestamp(first));
            }
            assert forall|ts: nat| history.contains_timestamp(ts) implies !#[trigger] history.value(ts) by {
                assert(ts == first);
                assert(history.get(ts) == Some((false, view@)));
            }
            assert(history_through(history, first, first, false));
            assert(exists|last: nat| #[trigger] history_through(history, first, last, false));
        }
        let tracked state = (perm, authority);
        proof {
            assert(state.0.loc() == key.0);
            assert(state.1.id() == key.1);
            assert(state.1@ == false);
            assert(history_through(state.0.hist(), key.2, first, state.1@));
            assert(exists|end: nat| #[trigger] history_through(state.0.hist(), key.2, end, state.1@));
            assert(GateInvariant::inv(key, state));
        }
        let tracked invariant = ObjectiveInvariant::<_, _, GateInvariant>::new(key, state, namespace);
        (ReturnGate { atomic, invariant: Tracked(invariant) }, Tracked(right))
    }};
    proof_with! { |= _right }
    gate
}

impl ReturnGate {
    #[verus_spec(accepted =>
        with Tracked(view): Tracked<&mut ViewSeen>,
             Tracked(closed): Tracked<Option<&GhostVar<bool>>>
             -> receipt: Ghost<(UpdateData, CellId, AtomicPointsTo<bool>)>
        requires closed is Some ==> closed.unwrap().id() == self.owner_id() && closed.unwrap()@,
        ensures
            closed is Some ==> !accepted,
            receipt@.1 == self.location(),
            receipt@.2.loc() == self.location(),
            receipt@.2.hist().contains_timestamp(receipt@.0.load_timestamp),
            accepted == !receipt@.2.hist().value(receipt@.0.load_timestamp),
            receipt@.0.success_order == Ordering::Relaxed,
            receipt@.0.failure_order == Some(Ordering::Relaxed),
            receipt@.0.weak == Some(false),
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[inline]
    pub(super) fn accepts_return(&self) -> bool {
        let (accepted, _receipt) = verus_exec_expr! {{
            proof { use_type_invariant(self); }
            let accepted;
            let ghost receipt;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut perm, authority) = state;
                let ghost old_history = perm.hist();
                let ghost was_closed = authority@;
                let ghost old_perm = perm;
                let ghost first = self.invariant@.constant().2;
                let ghost last = choose|last: nat| #[trigger] history_through(old_history, first, last, authority@);
                proof {
                    if let Some(closed_witness) = closed {
                        authority.agree(closed_witness);
                    }
                }
                let (result, Ghost(update)) = self.atomic.compare_exchange(
                    false, false, Ordering::Relaxed, Ordering::Relaxed, Tracked(view), Tracked(&mut perm),
                );
                match result {
                    Ok(_) => {
                        proof {
                            reads_last(old_history, first, last, authority@, update.load_timestamp);
                            assert(old_history.get(last) == Some((false, update.load_message_view)));
                            assert(old_history.value(last) == false);
                            assert(!authority@);
                            append_gate_write(old_history, first, last, false, update.store_message_view);
                            assert(history_through(perm.hist(), first, last + 1, authority@));
                            assert(exists|end: nat| #[trigger] history_through(perm.hist(), first, end, authority@));
                            state = (perm, authority);
                        }
                        accepted = true;
                    }
                    Err(_) => {
                        proof {
                            assert(old_history.get(update.load_timestamp) == Some((true, update.load_message_view)));
                            assert(old_history.value(update.load_timestamp));
                            assert(was_closed);
                            assert(perm.hist() == old_history);
                            assert(history_through(perm.hist(), first, last, authority@));
                            assert(exists|end: nat| #[trigger] history_through(perm.hist(), first, end, authority@));
                            state = (perm, authority);
                        }
                        accepted = false;
                    }
                }
                proof {
                    let ghost key = self.invariant@.constant();
                    assert(state.0.loc() == key.0);
                    assert(state.1.id() == key.1);
                    let ghost end = if accepted { last + 1 } else { last };
                    assert(history_through(state.0.hist(), first, end, state.1@));
                    assert(exists|ts: nat| #[trigger] history_through(state.0.hist(), first, ts, state.1@));
                    assert(GateInvariant::inv(key, state));
                    assert(old_perm.hist() == old_history);
                    assert(old_history.contains_timestamp(update.load_timestamp));
                    receipt = (update, self.location(), old_perm);
                }
            });
            (accepted, Ghost(receipt))
        }};
        proof_with! { |= _receipt }
        accepted
    }

    #[verus_spec(_ =>
        with Tracked(view): Tracked<&mut ViewSeen>,
             Tracked(right): Tracked<&mut GhostVar<bool>>
             -> receipt: Ghost<UpdateData>
        requires old(right).id() == self.owner_id(), !old(right)@,
        ensures
            final(right).id() == self.owner_id(),
            final(right)@,
            receipt@.success_order == Ordering::Relaxed,
        opens_invariants [self.namespace()]
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside unit"
    )]
    pub(super) fn close(&self) {
        let _receipt = verus_exec_expr! {{
            proof { use_type_invariant(self); }
            let ghost receipt;
            open_atomic_invariant!(self.invariant.borrow().inner() => state => {
                let tracked (mut perm, mut authority) = state;
                let ghost old_history = perm.hist();
                let ghost first = self.invariant@.constant().2;
                let ghost last = choose|last: nat| #[trigger] history_through(old_history, first, last, authority@);
                proof { authority.agree(right); }
                let (_, Ghost(update)) = self.atomic.swap(
                    true, Ordering::Relaxed, Tracked(view), Tracked(&mut perm),
                );
                proof {
                    reads_last(old_history, first, last, false, update.load_timestamp);
                    append_gate_write(old_history, first, last, true, update.store_message_view);
                    authority.update(right, true);
                    assert(history_through(perm.hist(), first, last + 1, authority@));
                    assert(exists|end: nat| #[trigger] history_through(perm.hist(), first, end, authority@));
                    state = (perm, authority);
                    let key = self.invariant@.constant();
                    assert(state.0.loc() == key.0);
                    assert(state.1.id() == key.1);
                    assert(exists|end: nat| #[trigger] history_through(state.0.hist(), key.2, end, state.1@));
                    assert(GateInvariant::inv(key, state));
                    receipt = update;
                }
            });
            Ghost(receipt)
        }};
        proof_with! { |= _receipt }
        ()
    }
}
