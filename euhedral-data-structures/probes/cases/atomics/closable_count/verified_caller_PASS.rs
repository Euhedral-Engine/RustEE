// expect: verified
// A verified caller in another crate enters, leaves only what it entered (directly and through a guard) and closes
// the count if it is empty; a false result hands its right back unspent.
use euhedral_data_structures::atomics::{ClosableCount, CountMachine, Leaving};
use euhedral_weak_memory::thread_view::*;
use vstd::prelude::*;

verus! {

fn round_trip(c: &ClosableCount)
    requires
        c.wf(),
{
    let tracked mut vs = ViewSeen::new();
    let (_, Tracked(first), _) = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None));
    let _ = c.leave_proved(1, Tracked(&mut vs), Tracked(first));
    let (_, Tracked(second), _) = c.enter_proved(Tracked(&mut vs), Ghost(None), Tracked(None));
    let leaving = Leaving::new_proved(c);
    leaving.add_proved(1, Tracked(second));
    let _ = leaving.leave_now_proved(Tracked(&mut vs));
    let right = c.close_if_empty_right();
    let (closed, _, _, _, Tracked(spent)) =
        c.close_if_empty_proved(Tracked(&mut vs), Tracked(None), Ghost(None), Tracked(None), right);
    assert(!closed ==> spent is Err);
}

} // verus!
