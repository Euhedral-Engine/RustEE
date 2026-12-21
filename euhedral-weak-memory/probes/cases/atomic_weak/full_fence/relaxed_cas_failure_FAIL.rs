// expect: error error: assertion failed
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
use vstd::prelude::*;

verus! {

fn relaxed_failure_has_no_sc_event(Ghost(attempt): Ghost<Event>) {
    let (flag, Tracked(mut points_to), Tracked(mut view), _) = PAtomicWeakBool::new(true);
    let (result, Ghost(update)) = flag.compare_exchange(
        false, true, Ordering::SeqCst, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut points_to),
    );
    if result.is_err() {
        assert(attempt.occurred() && attempt.kind() == (EventKind::FailedCas {
            location: flag.loc(), source: update.load_timestamp,
        }));
    }
}

} // verus!
