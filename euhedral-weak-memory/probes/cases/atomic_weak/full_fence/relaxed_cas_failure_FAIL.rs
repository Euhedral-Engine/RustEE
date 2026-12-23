// expect: error error: assertion failed
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
use vstd::prelude::*;
use vstd::thread::ghost_thread_id;

verus! {

fn relaxed_failure_has_no_sc_event() {
    let (flag, Tracked(mut points_to), Tracked(mut view), _) = PAtomicWeakBool::new(true);
    let (result, Ghost(update)) = flag.compare_exchange(
        false, true, Ordering::SeqCst, Ordering::Relaxed, Tracked(&mut view), Tracked(&mut points_to),
    );
    if result.is_err() {
        let tracked caller = ghost_thread_id();
        assert(exists|attempt: Event|
            #[trigger] attempt.occurred()
            && attempt.execution() == execution()
            && attempt.thread() == caller@
            && attempt.kind() == (EventKind::FailedCas {
                location: flag.loc(), source: update.load_timestamp,
            }));
    }
}

} // verus!
