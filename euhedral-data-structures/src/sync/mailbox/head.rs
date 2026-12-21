// verus: proven
//! Native slot accesses and custody at each atomic write.

#[cfg(verus_keep_ghost)]
use super::history::Exchange;
#[cfg(verus_keep_ghost)]
use super::types::ExchangeStep;
use super::types::{History, Observation, SlotInvariant, SlotLease};
use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakPtr};
use euhedral_weak_memory::thread_view::{ViewAt, ViewSeen};
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::thread::IsThread;

#[cfg(verus_keep_ghost)]
use super::state::{append_write, occupant, owns};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{EventKind, records};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
#[cfg(verus_keep_ghost)]
use vstd::open_atomic_invariant_in_proof;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

#[allow(dead_code, reason = "native builds erase the access receipt")]
pub(super) ghost enum Action {
    EmptyRead(nat),
    Swap { source: (nat, Option<Loc>), written: (nat, Option<Loc>) },
}

#[allow(dead_code, reason = "the native build erases this proof state")]
pub(super) tracked struct Ticket {
    owner: Ghost<InstanceId>,
    credit: (GhostVarAuth<()>, GhostVar<()>),
}

#[allow(dead_code, reason = "the native build erases this proof state")]
pub(super) tracked struct Completed {
    ticket: Ticket,
    action: Ghost<Action>,
}




impl Ticket {
    pub closed spec fn owner(&self) -> InstanceId { self.owner@ }
}

impl Completed {
    pub closed spec fn ticket(&self) -> Ticket { self.ticket }
    pub closed spec fn action(&self) -> Action { self.action@ }
}

type NativeRead<T> = (
    *mut T, Tracked<Observation>, Ghost<Option<Event>>, Tracked<Option<IsThread>>,
    Tracked<Option<Completed>>, Tracked<Option<Ticket>>,
);
type NativeSwap<T> = (
    *mut T, Tracked<Option<SlotLease<T>>>, Tracked<Observation>, Tracked<Observation>,
    Ghost<Option<Event>>, Tracked<Option<IsThread>>, Tracked<Completed>,
);
type EmptyHead<T> = (Head<T>, Tracked<ViewSeen>);
type FinalSlot<T> = (*mut T, Tracked<Option<SlotLease<T>>>, Tracked<ViewSeen>, Tracked<Observation>);

#[verifier::accept_recursive_types(T)]
#[allow(dead_code, reason = "the native build erases this proof state")]
pub(super) tracked struct DropReady<T> {
    point: AtomicPointsTo<*mut T>,
    slot: Option<ViewAt<SlotLease<T>>>,
    last: Observation,
}



impl<T> DropReady<T> {
    pub closed spec fn loc(&self) -> CellId { self.point.loc() }
    pub closed spec fn last(&self) -> Observation { self.last }

    pub closed spec fn valid(&self) -> bool {
        let tip = self.last.element().0;
        let history = self.point.hist();
        let lease = if self.slot.is_some() { Some(self.slot.unwrap().value()) } else { None };
        &&& history.is_max_timestamp(tip)
        &&& occupant(lease) == self.last.element().1
        &&& owns(lease, history.value(tip))
        &&& self.slot.is_some() ==> {
            &&& history.thread_view(tip).contains(self.slot.unwrap().thread_view())
            &&& self.slot.unwrap().thread_view().contains(self.slot.unwrap().value().0.initialized_at())
        }
    }

    proof fn seal_for_drop(
        tracked owned_inv: SlotInvariant<T>,
        tracked history: &History,
    ) -> (tracked ready: Self)
        requires owned_inv.constant().1 == history.id(),
        ensures
            ready.valid(),
            ready.loc() == owned_inv.constant().0,
            ready.last().instance_id() == history.id(),
        opens_invariants [owned_inv.namespace()]
    {
        let tracked ((point, (tip, writes)), slot) = owned_inv.into_inner();
        let tracked last = history.observe(tip.value(), writes.value()[tip.value()], &writes);
        DropReady { point, slot, last }
    }

}

#[verifier::accept_recursive_types(T)]
pub(super) struct Head<T> {
    atomic: PAtomicWeakPtr<T>,
    #[allow(dead_code, reason = "history authority is erased")]
    history: Tracked<History>,
    #[allow(dead_code, reason = "custody is erased")]
    invariant: Tracked<Option<SlotInvariant<T>>>,
}

impl<T> Head<T> {
    pub closed spec fn detached(&self) -> bool { self.invariant@.is_none() }

    pub closed spec fn wf(&self) -> bool {
        &&& self.invariant@.is_some()
        &&& self.invariant@.unwrap().constant().0 == self.atomic.loc()
        &&& self.invariant@.unwrap().constant().1 == self.history@.id()
        &&& self.invariant@.unwrap().constant().2@ == ptr::null_mut::<T>()
    }

    pub closed spec fn loc(&self) -> CellId { self.atomic.loc() }
    pub closed spec fn history_id(&self) -> InstanceId { self.history@.id() }
    pub closed spec fn namespace(&self) -> int { self.invariant@.unwrap().namespace() }

    pub closed spec fn sees(&self, view: ThreadView, stamp: nat) -> bool {
        exists|point: AtomicPointsTo<*mut T>| #![trigger point.get_timestamp(view)]
            point.loc() == self.loc()
                && point.get_timestamp(view).is_some() && stamp <= point.get_timestamp(view).unwrap()
    }

    proof fn use_seen(&self, point: AtomicPointsTo<*mut T>, view: ThreadView, stamp: nat)
        requires point.loc() == self.loc(), self.sees(view, stamp),
        ensures point.get_timestamp(view).is_some(), stamp <= point.get_timestamp(view).unwrap(),
    {
        let prior = choose|prior: AtomicPointsTo<*mut T>| #![trigger prior.get_timestamp(view)]
            prior.loc() == self.loc()
                && prior.get_timestamp(view).is_some() && stamp <= prior.get_timestamp(view).unwrap();
        prior.get_timestamp_loc(point, view);
    }

    proof fn record_seen(&self, point: AtomicPointsTo<*mut T>, view: ThreadView, stamp: nat)
        requires point.loc() == self.loc(), point.get_timestamp(view).is_some(),
            stamp <= point.get_timestamp(view).unwrap(),
        ensures self.sees(view, stamp),
    {}

    pub(super) proof fn preserve_seen(&self, before: ThreadView, after: ThreadView, stamp: nat)
        requires after.contains(before), self.sees(before, stamp),
        ensures self.sees(after, stamp),
    {
        let point = choose|point: AtomicPointsTo<*mut T>| #![trigger point.get_timestamp(before)]
            point.loc() == self.loc()
                && point.get_timestamp(before).is_some() && stamp <= point.get_timestamp(before).unwrap();
        point.get_timestamp_monotonic(after, before);
    }

    #[inline(always)]
    pub(super) fn begin(&self) -> (ticket: Tracked<Ticket>)
        requires self.wf(),
        ensures ticket@.owner() == self.history_id(),
        opens_invariants none
        no_unwind
    {
        let tracked credit = GhostVarAuth::new(());
        let tracked ticket = Ticket { owner: Ghost(self.history_id()), credit };
        Tracked(ticket)
    }

    #[inline]
    pub(super) const fn new(Ghost(namespace): Ghost<int>) -> ((head, view): EmptyHead<T>)
        ensures head.wf(), head.namespace() == namespace,
        opens_invariants none
        no_unwind
    {
        let empty = ptr::null_mut();
        let (atomic, Tracked(point), view, Ghost(initial)) = PAtomicWeakPtr::new(empty);
        let tracked (Tracked(history), Tracked(tip), Tracked(writes), _, _) = History::empty(initial);
        let tracked invariant = euhedral_weak_memory::invariant::ObjectiveInvariant::new(
            (point.loc(), history.id(), Ghost(empty)),
            ((point, (tip, writes)), None),
            namespace,
        );
        (Self { atomic, history: Tracked(history), invariant: Tracked(Some(invariant)) }, view)
    }

    #[inline]
    pub(super) fn read<const SC: bool>(
        &self,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(floor): Ghost<Option<nat>>,
        Tracked(ticket): Tracked<Option<Ticket>>,
    ) -> ((pointer, observation, event, thread, done, pending): NativeRead<T>)
        requires
            self.wf(),
            floor.is_some() ==> self.sees(old(view)@, floor.unwrap()),
            ticket.is_some() ==> ticket.unwrap().owner() == self.history_id(),
        ensures
            floor.is_some() ==> floor.unwrap() <= observation@.element().0,
            self.sees(final(view)@, observation@.element().0),
            observation@.instance_id() == self.history_id(),
            done@.is_some() == (ticket.is_some() && pointer.addr() == 0),
            done@.is_some() ==> {
                &&& done@.unwrap().ticket() == ticket.unwrap()
                &&& done@.unwrap().action() == Action::EmptyRead(observation@.element().0)
            },
            pending@ == if pointer.addr() == 0 { None } else { ticket },
            observation@.element().1.is_none() == (pointer.addr() == 0),
            final(view)@.contains(old(view)@),
            SC == event@.is_some(),
            SC == thread@.is_some(),
            SC ==> {
                &&& records(*old(order), *final(order), thread@.unwrap(), event@.unwrap())
                &&& event@.unwrap().kind() == (EventKind::Load { location: self.loc(), source: observation@.element().0 })
            },
            !SC ==> *final(order) == *old(order),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let result;
        let tracked observed;
        let tracked done;
        let tracked pending;
        let ghost event;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            proof {
                if floor.is_some() {
                    self.use_seen(state.0.0, view@, floor.unwrap());
                }
            }
            let (value, Ghost(read), Ghost(receipt), Tracked(reader)) =
                self.atomic.load_ordered::<SC>(order, Tracked(&mut *view), Tracked(&state.0.0));
            result = value;
            proof {
                broadcast use group_view_history;
                let stamp = read.timestamp;
                event = receipt;
                thread = reader;
                let history = state.0.0.hist();
                let writes = state.0.1.1.value();
                assert(history.contains_timestamp(stamp));
                assert(history.value(stamp) == result);
                self.record_seen(state.0.0, view@, stamp);
                observed = self.history.borrow().observe(stamp, writes[stamp], &state.0.1.1);
                if result.addr() == 0 {
                    done = if ticket.is_some() {
                        Some(Completed { ticket: ticket.tracked_unwrap(), action: Ghost(Action::EmptyRead(stamp)) })
                    } else {
                        None
                    };
                    pending = None;
                } else {
                    pending = ticket;
                    done = None;
                }
            }
        });
        (result, Tracked(observed), Ghost(event), Tracked(thread), Tracked(done), Tracked(pending))
    }

    #[inline]
    pub(super) fn swap<const SC: bool>(
        &self,
        raw: *mut T,
        Tracked(input): Tracked<Option<SlotLease<T>>>,
        order: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(floor): Ghost<Option<nat>>,
        Tracked(ticket): Tracked<Ticket>,
    ) -> ((previous, removed, from, written, event, thread, done): NativeSwap<T>)
        requires
            self.wf(),
            ticket.owner() == self.history_id(),
            owns(input, raw),
            input.is_some() ==> old(view)@.contains(input.unwrap().0.initialized_at()),
            floor.is_some() ==> self.sees(old(view)@, floor.unwrap()),
        ensures
            owns(removed@, previous),
            done@.ticket() == ticket,
            done@.action() == (Action::Swap { source: from@.element(), written: written@.element() }),
            removed@.is_some() ==> final(view)@.contains(removed@.unwrap().0.initialized_at()),
            from@.instance_id() == self.history_id(),
            written@.instance_id() == self.history_id(),
            floor.is_some() ==> floor.unwrap() <= from@.element().0,
            self.sees(final(view)@, written@.element().0),
            self.sees(final(view)@, from@.element().0),
            from@.element().1 == occupant(removed@),
            written@.element() == (from@.element().0 + 1, occupant(input)),
            final(view)@.contains(old(view)@),
            SC == event@.is_some(),
            SC == thread@.is_some(),
            SC ==> {
                &&& records(*old(order), *final(order), thread@.unwrap(), event@.unwrap())
                &&& event@.unwrap().kind() == (EventKind::Write {
                    location: self.loc(), timestamp: written@.element().0, seq_cst: true,
                })
            },
            !SC ==> *final(order) == *old(order),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked prepared;
        let ghost before_join = view@;
        proof {
            broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
            prepared = if input.is_some() {
                let tracked (lease, ready) = ViewAt::new(input.tracked_unwrap());
                *view = view.join(ready);
                ThreadView::contains_trans(view@, before_join, lease.value().0.initialized_at());
                Some(lease.weaken(view@))
            } else {
                None
            };
            if floor.is_some() {
                self.preserve_seen(before_join, view@, floor.unwrap());
            }
        }
        let result;
        let tracked removed;
        let tracked retired;
        let tracked installed;
        let tracked done;
        let ghost event;
        let tracked thread;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            let ghost before = state.0.0;
            let ghost tip = state.0.1.0.value();
            let ghost writes = state.0.1.1.value();
            proof {
                if floor.is_some() {
                    self.use_seen(state.0.0, view@, floor.unwrap());
                }
            }
            let (value, Ghost(update), Ghost(receipt), Tracked(writer)) =
                self.atomic.swap_ordered::<SC>(raw, order, Tracked(&mut *view), Tracked(&mut state.0.0));
            result = value;
            proof {
                broadcast use group_view_history;
                event = receipt;
                thread = writer;
                let past = before.hist();
                let source = update.load_timestamp;
                assert(past.contains_timestamp(source));
                assert(past.value(source) == result);
                if source < tip {
                    self.history.borrow().successor_is_written(source, &state.0.1.0, &state.0.1.1);
                    assert(past.contains_timestamp(source + 1));
                }
                assert(source == tip);
                assert(update.load_message_view == past.thread_view(tip));
                let tracked outgoing = state.1;
                removed = if outgoing.is_some() {
                    let tracked lease = outgoing.tracked_unwrap();
                    ThreadView::contains_trans(view@, update.load_message_view, lease.thread_view());
                    ThreadView::contains_trans(view@, lease.thread_view(), lease.value().0.initialized_at());
                    Some(lease.into_inner(*view))
                } else {
                    None
                };
                let at = source + 1;
                let id = occupant(input);
                retired = self.history.borrow().observe(source, occupant(removed), &state.0.1.1);
                let tracked (Tracked(written), _) =
                    self.history.borrow().exchange(at, id, &mut state.0.1.0, &mut state.0.1.1);
                installed = written;
                done = Completed { ticket, action: Ghost(Action::Swap { source: retired.element(), written: installed.element() }) };
                append_write(past, writes, at, raw, update.store_message_view, id);
                self.record_seen(state.0.0, view@, at);
                self.record_seen(state.0.0, view@, source);
                let now = state.0.0.hist();
                assert forall|stamp: nat| #[trigger] now.contains_timestamp(stamp)
                    implies stamp <= at by {
                    if stamp != at {
                        assert(past.contains_timestamp(stamp));
                    }
                }
                state.1 = prepared;
            }
        });
        (result, Tracked(removed), Tracked(retired), Tracked(installed), Ghost(event), Tracked(thread), Tracked(done))
    }

    pub(super) proof fn same_write(tracked &self, tracked a: &Observation, tracked b: &Observation)
        requires a.instance_id() == self.history_id(), b.instance_id() == self.history_id(),
        ensures a.element().0 == b.element().0 ==> a.element().1 == b.element().1,
    {
        self.history.borrow().same_write(a.element(), b.element(), a, b);
    }

    pub(super) proof fn successor(
        tracked &self,
        tracked credit: OpenInvariantCredit,
        tracked earlier: &Observation,
        tracked later: &Observation,
    ) -> (tracked step: ExchangeStep)
        requires
            self.wf(),
            earlier.instance_id() == self.history_id(),
            later.instance_id() == self.history_id(),
            earlier.element().0 < later.element().0,
        ensures
            step.instance_id() == self.history_id(),
            step.element().source == earlier.element(),
            step.element().written.0 == earlier.element().0 + 1,
            step.element().written.0 <= later.element().0,
        opens_invariants [self.namespace()]
    {
        let tracked step;
        open_atomic_invariant_in_proof!(credit => self.invariant.borrow().tracked_borrow().inner() => state => {
            let tracked history = self.history.borrow();
            let early = earlier.element();
            let late = later.element();
            history.recorded(early, &state.0.1.1, earlier);
            history.recorded(late, &state.0.1.1, later);
            history.written_through(late.0, &state.0.1.0, &state.0.1.1);
            history.successor_is_written(early.0, &state.0.1.0, &state.0.1.1);
            let at = early.0 + 1;
            step = history.observe_exchange(
                Exchange { source: early, written: (at, state.0.1.1.value()[at]) },
                &state.0.1.1,
            );
        });
        step
    }

    #[inline]
    pub(super) fn debug_empty(&self) -> bool
        requires self.wf(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut view = ViewSeen::new();
        let result;
        open_atomic_invariant!(self.invariant.borrow().tracked_borrow().inner() => state => {
            let (value, _) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&state.0.0));
            result = value;
        });
        result.addr() == 0
    }

    #[inline(always)]
    pub(super) fn prepare_drop(&mut self) -> (ready: Tracked<DropReady<T>>)
        requires old(self).wf(),
        ensures
            final(self).detached(),
            final(self).history_id() == old(self).history_id(),
            ready@.valid(),
            ready@.loc() == old(self).loc(),
            final(self).loc() == old(self).loc(),
            ready@.last().instance_id() == old(self).history_id(),
        opens_invariants [old(self).namespace()]
        no_unwind
    {
        let tracked invariant = self.invariant.borrow_mut().tracked_take();
        Tracked(DropReady::seal_for_drop(invariant, self.history.borrow()))
    }

    #[inline]
    pub(super) fn take_for_drop(&mut self, Tracked(ready): Tracked<DropReady<T>>)
        -> ((pointer, contents, seen, last): FinalSlot<T>)
        requires old(self).detached(), ready.valid(), ready.loc() == old(self).loc(),
        ensures
            owns(contents@, pointer),
            contents@.is_some() ==> seen@@.contains(contents@.unwrap().0.initialized_at()),
            last@ == ready.last(),
            last@.element().1 == occupant(contents@),
            final(self).detached(),
            final(self).history_id() == old(self).history_id(),
        opens_invariants none
        no_unwind
    {
        let tracked DropReady { point, slot, last } = ready;
        let ghost tip = last.element().0;
        let (pointer, Tracked(seen)) = self.atomic.read_for_drop(Tracked(point), Ghost(tip));
        let tracked owned;
        proof {
            owned = if slot.is_some() {
                let tracked lease = slot.tracked_unwrap();
                ThreadView::contains_trans(seen@, point.hist().thread_view(tip), lease.thread_view());
                ThreadView::contains_trans(seen@, lease.thread_view(), lease.value().0.initialized_at());
                Some(lease.into_inner(seen))
            } else {
                None
            };
        }
        (pointer, Tracked(owned), Tracked(seen), Tracked(last))
    }
}

} // verus!
