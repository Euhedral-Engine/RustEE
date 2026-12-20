// expect: verified
// A machine storing a view-wrapped permission: objective, so the macro accepts it. Expected: accepted.
use verus_state_machines_macros::tokenized_state_machine;
use vstd::cell::pcell::PointsTo;
use vstd::invariant::*;
use vstd::prelude::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::*;

verus! {
tokenized_state_machine!(Store {
    fields {
        #[sharding(variable)]
        pub full: bool,
        #[sharding(storage_option)]
        pub perm: Option<ViewAt<PointsTo<u64>>>,
    }
    init!{
        initialize(p: Option<ViewAt<PointsTo<u64>>>) {
            init full = p is Some;
            init perm = p;
        }
    }
    #[invariant]
    pub fn full_matches(&self) -> bool { self.full == (self.perm is Some) }
    #[inductive(initialize)]
    fn initialize_inductive(post: Self, p: Option<ViewAt<PointsTo<u64>>>) {}
});
pub struct P;
impl InvariantPredicate<int, Store::full> for P {
    open spec fn inv(k: int, v: Store::full) -> bool { true }
}
} // verus!

euhedral_weak_memory::objective_tokens!(Store { full });

verus! {
proof fn publish(tracked t: Store::full) {
    let tracked _i = ObjectiveInvariant::<int, Store::full, P>::new(0, t, 0);
}
} // verus!
