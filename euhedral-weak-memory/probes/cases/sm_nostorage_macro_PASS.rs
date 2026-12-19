// expect: verified
// A machine with no storage: the macro accepts its tokens into an objective invariant. Expected: accepted.
use verus_state_machines_macros::tokenized_state_machine;
use vstd::invariant::*;
use vstd::prelude::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;

verus! {
tokenized_state_machine!(Flag {
    fields {
        #[sharding(variable)]
        pub on: bool,
    }
    init!{ initialize() { init on = false; } }
    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}
});
pub struct P;
impl InvariantPredicate<int, Flag::on> for P {
    open spec fn inv(k: int, v: Flag::on) -> bool { true }
}
} // verus!

euhedral_weak_memory::objective_tokens!(Flag { on });

verus! {
proof fn publish(tracked t: Flag::on) {
    let tracked _i = ObjectiveInvariant::<int, Flag::on, P>::new(0, t, 0);
}
} // verus!
