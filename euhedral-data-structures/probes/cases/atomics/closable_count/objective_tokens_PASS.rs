// expect: verified
// A verified caller can keep each of the count's caller-side tokens in an invariant of its own. The entries that
// `enter` and `keep` return come as one vstd multiset token, which is not objective: the caller keeps each entry.
use euhedral_data_structures::atomics::{CountMachine, Entry};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;

verus! {

pub struct Any;

impl<V> InvariantPredicate<(), V> for Any {
    open spec fn inv(k: (), v: V) -> bool {
        true
    }
}

proof fn keep_entries(tracked t: CountMachine::entries) -> (tracked i: ObjectiveInvariant<(), CountMachine::entries, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_held_entry(tracked held: CountMachine::entries_multiset, e: Entry) -> (tracked i: ObjectiveInvariant<(), CountMachine::entries, Any>)
    requires
        held.multiset().contains(e),
{
    let tracked mut held = held;
    let tracked t = held.remove(e);
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_closed_at(tracked t: CountMachine::closed_at) -> (tracked i: ObjectiveInvariant<(), CountMachine::closed_at, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_state_at(tracked t: CountMachine::state_at) -> (tracked i: ObjectiveInvariant<(), CountMachine::state_at, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_rights(tracked t: CountMachine::close_if_empty_rights) -> (tracked i: ObjectiveInvariant<(), CountMachine::close_if_empty_rights, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_enter_rights(tracked t: CountMachine::enter_rights) -> (tracked i: ObjectiveInvariant<(), CountMachine::enter_rights, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_joined(tracked t: CountMachine::joined) -> (tracked i: ObjectiveInvariant<(), CountMachine::joined, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_left(tracked t: CountMachine::left) -> (tracked i: ObjectiveInvariant<(), CountMachine::left, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

proof fn keep_closed_if_empty(tracked t: CountMachine::closed_if_empty) -> (tracked i: ObjectiveInvariant<(), CountMachine::closed_if_empty, Any>) {
    ObjectiveInvariant::new((), t, 3)
}

} // verus!
