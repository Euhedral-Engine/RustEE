// verus: proven
//! An occupied word holds the permission for exactly the pointer it publishes.

use core::ptr;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

verus! {

broadcast use group_view_history;

type Key = (CellId, ThreadView);
type Custody<T> = Option<ViewAt<PointsTo<T>>>;
type State<T> = (AtomicPointsTo<*mut T>, (Ghost<nat>, Custody<T>));
type Invariant<T> = ObjectiveInvariant<Key, State<T>, Slot>;
type Initial<T> = (Tracked<ViewSeen>, Ghost<(AtomicPointsTo<*mut T>, nat)>);
type Owner<T> = Option<PointsTo<T>>;

pub open spec fn owns<T>(p: *mut T, owner: Owner<T>) -> bool {
    &&& owner.is_some() == (p.addr() != 0)
    &&& owner matches Some(x) ==> x.ptr() == p && x.is_init()
}

struct Slot;

impl<T> InvariantPredicate<Key, State<T>> for Slot {
    open spec fn inv(key: Key, state: State<T>) -> bool {
        let h = state.0.hist();
        let tip = state.1.0@;
        let held = state.1.1;
        &&& key.0 == state.0.loc()
        &&& h.is_max_timestamp(tip)
        &&& forall|t: nat| #[trigger] h.get(t).is_some() && t < tip ==> h.contains_timestamp(t + 1)
        &&& owns(h.value(tip), if held.is_some() { Some(held.unwrap().value()) } else { None })
        &&& held matches Some(owner) ==> h.thread_view(tip).contains(owner.thread_view())
            || key.1.contains(owner.thread_view())
    }
}

#[verifier::accept_recursive_types(T)]
pub struct Home<T> {
    word: PAtomicWeakPtr<T>,
    #[allow(dead_code, reason = "erased custody and history")]
    inv: Tracked<Option<Invariant<T>>>,
}

pub type Update<T> = Ghost<(AtomicPointsTo<*mut T>, AtomicPointsTo<*mut T>, UpdateData, ThreadView)>;
pub type Exchange<T> = (Update<T>, Tracked<Owner<T>>);

impl<T> Home<T> {
    pub closed spec fn ready(&self, view: ThreadView) -> bool {
        &&& self.inv@.is_some()
        &&& self.inv@.unwrap().constant().0 == self.word.loc()
        &&& view.contains(self.inv@.unwrap().constant().1)
    }

    pub proof fn retain_access(&self, before: ThreadView, after: ThreadView)
        requires self.ready(before), after.contains(before),
        ensures self.ready(after),
    {}

    pub closed spec fn location(&self) -> CellId { self.word.loc() }
    pub closed spec fn detached(&self) -> bool { self.inv@.is_none() }

    pub open spec fn removed(&self, receipt: Exchange<T>, before: ThreadView, after: ThreadView,
        previous: *mut T, written: *mut T, order: Ordering) -> bool {
        let (prior, next, up, entry) = receipt.0@;
        &&& prior.loc() == self.location()
        &&& prior.hist().is_max_timestamp(up.load_timestamp)
        &&& up.success_order == order && up.failure_order.is_none()
        &&& entry.contains(before)
        &&& update_success(prior, next, entry, after, previous, written, order, up)
        &&& owns(previous, receipt.1@)
        &&& after.contains(up.load_message_view)
        &&& self.ready(after)
    }

    proof fn advance(key: Key, prior: State<T>, next: AtomicPointsTo<*mut T>, up: UpdateData,
        entry: ThreadView, after: ThreadView, previous: *mut T, written: *mut T, incoming: Custody<T>)
        requires
            Slot::inv(key, prior), entry.contains(key.1),
            owns(written, if incoming.is_some() { Some(incoming.unwrap().value()) } else { None }),
            incoming matches Some(x) ==> entry.contains(x.thread_view()) && up.success_order == Ordering::AcqRel,
            up.success_order == Ordering::Acquire || up.success_order == Ordering::AcqRel,
            update_success(prior.0, next, entry, after, previous, written, up.success_order, up),
        ensures
            prior.1.0@ == up.load_timestamp,
            owns(previous, if prior.1.1.is_some() { Some(prior.1.1.unwrap().value()) } else { None }),
            prior.1.1 matches Some(x) ==> after.contains(x.thread_view()),
            Slot::inv(key, (next, (Ghost(up.load_timestamp + 1), incoming))),
    {
        let h = prior.0.hist();
        let t = up.load_timestamp;
        assert(h.get(t).is_some());
        assert(!h.contains_timestamp(t + 1));
        if t < prior.1.0@ { assert(h.contains_timestamp(t + 1)); }
        let n = next.hist();
        assert forall|i: nat| #[trigger] n.contains_timestamp(i) implies i <= t + 1 by {
            if i != t + 1 { assert(h.contains_timestamp(i)); }
        }
        assert forall|i: nat| #[trigger] n.get(i).is_some() && i < t + 1 implies n.contains_timestamp(i + 1) by {
            assert(h.get(i).is_some());
            if i < t { assert(h.contains_timestamp(i + 1)); }
        }
    }

    #[inline]
    const fn initialize(value: *mut T, Tracked(input): Tracked<Owner<T>>)
        -> ((home, init): (Self, Initial<T>))
        requires owns(value, input),
        ensures home.ready(init.0@@), init.1@.0.loc() == home.location(),
            init.1@.0.hist().get_value(init.1@.1) == Some(value),
    {
        let (word, Tracked(point), Tracked(mut view), Ghost(first)) = PAtomicWeakPtr::new(value);
        let tracked mut held = None;
        proof {
            if input.is_some() {
                let tracked (owner, prepared) = ViewAt::new(input.tracked_unwrap());
                held = Some(owner);
                view = view.join(prepared);
            }
        }
        let tracked inv = ObjectiveInvariant::new((word.loc(), view@), (point, (Ghost(first), held)), 0);
        (Self { word, inv: Tracked(Some(inv)) }, (Tracked(view), Ghost((point, first))))
    }

    #[inline]
    pub const fn empty() -> ((home, init): (Self, Initial<T>))
        ensures home.ready(init.0@@), init.1@.0.loc() == home.location(),
            init.1@.0.hist().get_value(init.1@.1) == Some(ptr::null_mut()),
    {
        Self::initialize(ptr::null_mut(), Tracked(None))
    }

    #[inline]
    fn exchange<const PUT: bool>(&self, value: *mut T, Tracked(input): Tracked<Owner<T>>,
        Tracked(view): Tracked<&mut ViewSeen>) -> ((previous, receipt): (*mut T, Exchange<T>))
        requires self.ready(old(view)@), owns(value, input), PUT == (value.addr() != 0),
        ensures self.removed(receipt, old(view)@, final(view)@, previous, value,
            if PUT { Ordering::AcqRel } else { Ordering::Acquire }),
    {
        let order = if PUT { Ordering::AcqRel } else { Ordering::Acquire };
        let tracked mut incoming = None;
        proof {
            if input.is_some() {
                let tracked (held, prepared) = ViewAt::new(input.tracked_unwrap());
                incoming = Some(held);
                *view = view.join(prepared);
            }
        }
        let ghost entry = view@;
        let previous;
        let tracked removed;
        let ghost change;
        open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
            let ghost prior = state;
            let (old_value, Ghost(up)) = self.word.swap(value, order, Tracked(&mut *view), Tracked(&mut state.0));
            previous = old_value;
            proof {
                Self::advance(self.inv@.unwrap().constant(), prior, state.0, up, entry, view@, old_value, value, incoming);
                removed = if state.1.1.is_some() { Some(state.1.1.tracked_take().into_inner(*view)) } else { None };
                change = (prior.0, state.0, up, entry);
                state.1 = (Ghost(up.load_timestamp + 1), incoming);
            }
        });
        (previous, (Ghost(change), Tracked(removed)))
    }
}

} // verus!

#[verus_verify]
impl<T> Home<T> {
    #[verus_spec(home =>
        with Tracked(input): Tracked<Owner<T>> -> init: (Tracked<ViewSeen>, Ghost<(AtomicPointsTo<*mut T>, nat)>)
        requires owns(value, input),
        ensures home.ready(init.0@@), init.1@.0.loc() == home.location(),
            init.1@.0.hist().get_value(init.1@.1) == Some(value),
    )]
    pub fn new(value: *mut T) -> Self {
        let (home, _receipt) = verus_exec_expr! { Self::initialize(value, Tracked(input)) };
        proof_with! { |= _receipt }
        home
    }

    #[inline]
    #[verus_spec(previous =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Exchange<T>
        requires self.ready(old(view)@),
        ensures self.removed(receipt, old(view)@, final(view)@, previous, ptr::null_mut(), Ordering::Acquire),
    )]
    pub fn take(&self) -> *mut T {
        let (previous, _receipt) = verus_exec_expr! {
            self.exchange::<false>(ptr::null_mut(), Tracked(None), Tracked(view))
        };
        proof_with! { |= _receipt }
        previous
    }

    #[inline]
    #[verus_spec(previous =>
        with Tracked(input): Tracked<PointsTo<T>>, Tracked(view): Tracked<&mut ViewSeen> -> receipt: Exchange<T>
        requires self.ready(old(view)@), owns(value, Some(input)),
        ensures self.removed(receipt, old(view)@, final(view)@, previous, value, Ordering::AcqRel),
    )]
    pub fn put(&self, value: *mut T) -> *mut T {
        let (previous, _receipt) = verus_exec_expr! {
            self.exchange::<true>(value, Tracked(Some(input)), Tracked(view))
        };
        proof_with! { |= _receipt }
        previous
    }

    #[inline]
    #[verus_spec(accepted =>
        with Tracked(input): Tracked<PointsTo<T>>, Tracked(view): Tracked<&mut ViewSeen>
            -> receipt: (Exchange<T>, Ghost<*mut T>)
        requires self.ready(old(view)@), owns(value, Some(input)),
        ensures
            self.ready(final(view)@), final(view)@.contains(old(view)@),
            accepted == (receipt.1@.addr() == 0),
            receipt.0.1@ == if accepted { None } else { Some(input) },
            ({
                let (prior, next, up, entry) = receipt.0.0@;
                &&& prior.loc() == self.location()
                &&& up.weak == Some(false) && up.failure_order == Some(Ordering::Relaxed)
                &&& up.success_order == Ordering::AcqRel && entry.contains(old(view)@)
                &&& if accepted {
                    prior.hist().is_max_timestamp(up.load_timestamp) &&
                        update_success(prior, next, entry, final(view)@, receipt.1@, value, Ordering::AcqRel, up)
                } else {
                    update_fail(prior, next, entry, final(view)@, receipt.1@, Ordering::Relaxed, up)
                }
            }),
    )]
    pub fn replace(&self, value: *mut T) -> bool {
        let (accepted, _receipt) = verus_exec_expr! {{
            let tracked (incoming, prepared) = ViewAt::new(input);
            proof { *view = view.join(prepared); }
            let ghost entry = view@;
            let outcome;
            let null = ptr::null_mut();
            let ghost receipt;
            let tracked retained;
            let ghost observed;
            open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
                let ghost prior = state;
                let (result, Ghost(up)) = self.word.compare_exchange(
                    null, value, Tracked(&mut *view), Tracked(&mut state.0),
                );
                outcome = result;
                proof {
                    receipt = (prior.0, state.0, up, entry);
                    match result {
                        Ok(previous) => {
                            Self::advance(self.inv@.unwrap().constant(), prior, state.0, up, entry, view@,
                                previous, value, Some(incoming));
                            assert(state.1.1.is_none());
                            state.1 = (Ghost(up.load_timestamp + 1), Some(incoming));
                            observed = previous;
                            retained = None;
                        },
                        Err(previous) => {
                            observed = previous;
                            retained = Some(incoming.into_inner(*view));
                        },
                    }
                }
            });
            (outcome.is_ok(), ((Ghost(receipt), Tracked(retained)), Ghost(observed)))
        }};
        proof_with! { |= _receipt }
        accepted
    }

    #[inline]
    #[verus_spec(value =>
        with Tracked(view): Tracked<ViewSeen> -> receipt: (Tracked<Owner<T>>, Ghost<(AtomicPointsTo<*mut T>, nat)>)
        requires old(self).ready(view@),
        ensures final(self).detached(), owns(value, receipt.0@),
            receipt.1@.0.loc() == old(self).location(),
            receipt.1@.0.hist().is_max_timestamp(receipt.1@.1),
            receipt.1@.0.hist().get_value(receipt.1@.1) == Some(value),
    )]
    pub fn take_for_drop(&mut self) -> *mut T {
        let (value, _receipt) = verus_exec_expr! {{
            let tracked inv = self.inv.borrow_mut().tracked_take();
            let tracked (pt, (Ghost(tip), held)) = inv.into_inner();
            let (value, Tracked(seen)) = self.word.read_for_drop(Tracked(pt), Ghost(tip));
            let tracked owner = if held.is_some() {
                Some(held.tracked_unwrap().into_inner(seen.join(view)))
            } else { None };
            (value, (Tracked(owner), Ghost((pt, tip))))
        }};
        proof_with! { |= _receipt }
        value
    }

    #[verus_spec(result =>
        with Tracked(view): Tracked<&mut ViewSeen> -> receipt: Ghost<(AtomicPointsTo<*mut T>, LoadData, *mut T)>
        requires self.ready(old(view)@),
        ensures receipt@.0.loc() == self.location(), receipt@.1.order == Ordering::Relaxed,
            result == (receipt@.2.addr() != 0),
            load_relaxed(receipt@.0, old(view)@, final(view)@, receipt@.2, receipt@.1.timestamp, receipt@.1.message_view),
    )]
    pub fn occupied(&self) -> bool {
        let (occupied, _receipt) = verus_exec_expr! {{
            let value;
            let ghost receipt;
            open_atomic_invariant!(self.inv.borrow().tracked_borrow().inner() => state => {
                let (pointer, Ghost(read)) = self.word.load(Ordering::Relaxed, Tracked(view), Tracked(&state.0));
                value = pointer;
                proof { receipt = (state.0, read, pointer); }
            });
            (value.addr() != 0, Ghost(receipt))
        }};
        proof_with! { |= _receipt }
        occupied
    }
}
