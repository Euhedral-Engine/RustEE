// expect: error error: precondition not satisfied
// The public `leave` takes the entry tokens with the entries, so a verified caller cannot leave an entry it holds no
// token for.
use euhedral_data_structures::atomics::ClosableCount;
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

#[verus_verify]
#[verus_spec(
    requires
        c.wf(),
)]
fn plain_leave_unentered(c: &ClosableCount) {
    proof_decl! {
        let tracked mut vs = ViewSeen::new();
        let tracked none = c.no_entries();
    }
    {
        proof_with! { Tracked(&mut vs), Tracked(none) }
        c.leave(1)
    };
}
