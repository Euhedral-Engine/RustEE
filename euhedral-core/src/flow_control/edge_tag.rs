// verus: proven
//! The downstream tag admits a single installer and publishes its release view.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use group_view_history;

pub(crate) const EMPTY: u8 = 0;
pub(crate) const INSTALLING: u8 = 1;
pub(crate) const READY: u8 = 2;

#[allow(dead_code, reason = "installer phases are erased from native code")]
pub(crate) ghost enum Phase {
    Empty,
    Installing,
    Ready(StoreData),
}

type Install = GhostVar<Phase>;
type Key = (CellId, nat, Loc);
type State = (AtomicPointsTo<u8>, (Option<Install>, GhostVarAuth<Phase>));
struct TagState;

impl InvariantPredicate<Key, State> for TagState {
    closed spec fn inv(key: Key, state: State) -> bool {
        let history = state.0.hist();
        &&& state.0.loc() == key.0
        &&& history.get_value(key.1) == Some(EMPTY)
        &&& state.1.0.is_some() == !history.contains_timestamp(key.1 + 1)
        &&& state.1.1.id() == key.2
        &&& state.1.0.is_some() == (state.1.1@ is Empty)
        &&& state.1.0 matches Some(install) ==> install.id() == key.2
            && install@ is Empty
        &&& state.1.0.is_none() ==> history.get_value(key.1 + 1) == Some(INSTALLING)
        &&& state.1.1@ matches Phase::Ready(write) ==> write.order == Ordering::SeqCst
            && write.timestamp != key.1 && write.timestamp != key.1 + 1
            && history.get(write.timestamp) == Some((READY, write.message_view))
        &&& forall|t: nat| #[trigger] history.contains_timestamp(t) ==> {
            ||| t == key.1
            ||| !state.1.0.is_some() && t == key.1 + 1
            ||| state.1.1@ matches Phase::Ready(write) && t == write.timestamp
        }
    }
}

pub(crate) struct EdgeTag {
    atomic: PAtomicWeakU8,
    #[allow(dead_code, reason = "erased tag history and installation permission")]
    invariant: Tracked<ObjectiveInvariant<Key, State, TagState>>,
}

impl EdgeTag {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.atomic.loc() == self.invariant@.constant().0
    }

    pub(crate) closed spec fn installer(&self) -> Loc {
        self.invariant@.constant().2
    }

    pub(crate) fn new() -> (tag: Self) {
        let (atomic, Tracked(point), Tracked(view), Ghost(first)) = PAtomicWeakU8::new(EMPTY);
        let tracked (authority, install) = GhostVarAuth::new(Phase::Empty);
        let ghost key = (atomic.loc(), first, install.id());
        proof {
            let history = point.hist();
            assert(history.get(first) == Some((EMPTY, view@)));
            assert forall|t: nat| #[trigger] history.contains_timestamp(t)
                implies t == first by {
                assert(history.get(t).is_some());
            }
            assert(TagState::inv(key, (point, (Some(install), authority))));
        }
        let tracked invariant = ObjectiveInvariant::new(key, (point, (Some(install), authority)), 0);
        Self { atomic, invariant: Tracked(invariant) }
    }

    #[inline]
    pub(crate) fn claim(&self) -> (out: (bool, Tracked<Option<(Install, ViewSeen)>>))
        ensures
            out.0 == out.1@.is_some(),
            out.1@ matches Some((install, _)) ==> install.id() == self.installer() && install@ is Installing,
    {
        proof { use_type_invariant(self); }
        let ghost key = self.invariant@.constant();
        let tracked mut view = ViewSeen::new();
        let won;
        let tracked mut install = None;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost before = state.0.hist();
            let (result, Ghost(update)) = self.atomic.compare_exchange(
                EMPTY, INSTALLING, Ordering::Acquire, Ordering::Acquire,
                Tracked(&mut view), Tracked(&mut state.0),
            );
            won = match result { Ok(_) => true, Err(_) => false };
            proof {
                if won {
                    assert(before.get_value(update.load_timestamp) == Some(EMPTY));
                    assert(update.load_timestamp == key.1);
                    assert(!before.contains_timestamp(key.1 + 1));
                    let after = state.0.hist();
                    assert(after == before.insert(key.1 + 1, INSTALLING, update.store_message_view));
                    let tracked mut right = state.1.0.tracked_unwrap();
                    state.1.0 = None;
                    state.1.1.update(&mut right, Phase::Installing);
                    install = Some(right);
                    assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                        implies t == key.1 || t == key.1 + 1 by {
                        if t != key.1 + 1 {
                            assert(before.contains_timestamp(t));
                        }
                    }
                }
                assert(TagState::inv(key, state));
            }
        });
        let tracked ticket = match install {
            Some(permission) => Some((permission, view)),
            None => None,
        };
        (won, Tracked(ticket))
    }

    #[inline]
    pub(crate) fn publish(&self, Tracked(ticket): Tracked<Option<(Install, ViewSeen)>>)
        -> (receipt: Ghost<StoreData>)
        requires ticket matches Some((install, _)) && install.id() == self.installer() && install@ is Installing,
        ensures receipt@.order == Ordering::SeqCst,
    {
        proof { use_type_invariant(self); }
        let tracked (mut install, mut view) = ticket.tracked_unwrap();
        let ghost key = self.invariant@.constant();
        let ghost mut receipt;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let ghost before = state.0.hist();
            proof {
                state.1.1.agree(&install);
                assert(state.1.1@ is Installing);
            }
            let Ghost(write) = self.atomic.store(READY, Ordering::SeqCst, Tracked(&mut view), Tracked(&mut state.0));
            proof {
                receipt = write;
                state.1.1.update(&mut install, Phase::Ready(write));
                let after = state.0.hist();
                assert(after == before.insert(write.timestamp, READY, write.message_view));
                assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                    implies t == key.1 || t == key.1 + 1 || t == write.timestamp by {
                    if t != write.timestamp {
                        assert(before.contains_timestamp(t));
                    }
                }
                assert(TagState::inv(key, state));
            }
        });
        Ghost(receipt)
    }

    #[inline]
    pub(crate) fn load(&self) -> (out: (u8, Ghost<LoadData>, Ghost<Option<StoreData>>))
        ensures
            out.0 == EMPTY || out.0 == INSTALLING || out.0 == READY,
            out.1@.order == Ordering::Acquire,
            (out.0 == READY) == out.2@.is_some(),
            out.2@ matches Some(write) ==> write.order == Ordering::SeqCst
                && write.timestamp == out.1@.timestamp
                && write.message_view == out.1@.message_view,
    {
        proof { use_type_invariant(self); }
        let ghost key = self.invariant@.constant();
        let tracked mut view = ViewSeen::new();
        let value;
        let ghost receipt;
        let ghost publication;
        open_atomic_invariant!(self.invariant.borrow().inner() => state => {
            let (tag, Ghost(load)) = self.atomic.load(Ordering::Acquire, Tracked(&mut view), Tracked(&state.0));
            value = tag;
            proof {
                receipt = load;
                assert(state.0.hist().get_value(load.timestamp) == Some(value));
                assert(state.0.hist().contains_timestamp(load.timestamp));
                publication = if value == READY {
                    match state.1.1@ {
                        Phase::Ready(write) => Some(write),
                        _ => None,
                    }
                } else {
                    None
                };
            }
        });
        (value, Ghost(receipt), Ghost(publication))
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
impl EdgeTag {
    pub(crate) fn tag_for_drop(&mut self) -> u8 {
        *self.atomic.word_for_drop(Tracked::assume_new(), Ghost::assume_new())
    }
}
