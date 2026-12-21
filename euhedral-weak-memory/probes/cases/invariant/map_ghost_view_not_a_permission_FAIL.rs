// expect: error error: expression has mode spec, expected mode proof
// Moving a map value out cannot turn a ghost view fact into a tracked permission.
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

proof fn extract(tracked mut journal: Map<nat, Ghost<ViewSeen>>) -> (tracked view: ViewSeen)
    requires journal.dom().contains(0),
{
    let tracked record = journal.tracked_remove(0);
    record@
}

} // verus!
