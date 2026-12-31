// verus: proven

use crate::frame_ordering::{
    ViewSeen, acquire_observes_release, draw_seed, new_seed, new_stopped_switch, sample_liveness,
    stop_shared,
};
use core::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {

fn a_switch_acquire_joins_the_release_when_it_reads_that_write() {
    let (switch, (Tracked(point), Tracked(mut writer), Ghost(first))) = new_stopped_switch();
    let tracked mut reader = ViewSeen::new();
    let ghost initial = point.hist();
    let tracked mut history = Some(point);
    let ((), Ghost(written)) = stop_shared(Some(&switch), Tracked(&mut writer), Tracked(&mut history));
    let tracked point = history.tracked_borrow();
    let (alive, Ghost(sampled)) = sample_liveness(Some(&switch), Tracked(&mut reader),
        Tracked(Some(point)));
    let ghost release = written.unwrap();
    let ghost acquire = sampled.unwrap();
    assert(release.store.timestamp != first);
    assert(acquire.stopped == !alive);
    proof {
        if acquire.load.timestamp == release.store.timestamp {
            acquire_observes_release(acquire, release, *point);
            assert(reader@.contains(writer@));
        }
    }

    let (_, Ghost(known_read)) = sample_liveness(Some(&switch), Tracked(&mut writer),
        Tracked(Some(point)));
    let ghost acquire = known_read.unwrap();
    assert(point.hist() == initial.insert(release.store.timestamp, true, release.store.message_view));
    assert(acquire.load.timestamp >= release.store.timestamp);
    let ghost observed = acquire.load.timestamp;
    assert(point.hist().get(observed).is_some());
    assert(point.hist().contains_timestamp(observed));
    proof {
        if observed != release.store.timestamp {
            assert(initial.get(observed) == point.hist().get(observed));
            assert(initial.contains_timestamp(observed));
            assert(observed == first);
        }
    }
    assert(first < release.store.timestamp);
    assert(acquire.load.timestamp == release.store.timestamp);
    proof {
        acquire_observes_release(acquire, release, *point);
    }
    assert(acquire.after.contains(release.after));
}

fn a_missing_switch_leaves_the_view_and_history_untouched() {
    let tracked mut seen = ViewSeen::new();
    let ghost before = seen@;
    let tracked mut history = None;
    let (alive, Ghost(read)) = sample_liveness(None, Tracked(&mut seen), Tracked(None));
    let ((), Ghost(write)) = stop_shared(None, Tracked(&mut seen), Tracked(&mut history));
    assert(alive && read.is_none() && write.is_none());
    assert(history.is_none() && seen@ == before);
}

fn seeds_report_separate_relaxed_operations(initial: u64, span: u64) {
    let (seeds, Tracked(mut history), Tracked(mut seen), Ghost(_first)) = new_seed(initial);
    let ghost before = seen@;
    let ghost prior = history;
    let (sampled, Ghost(draw)) = draw_seed(&seeds, span, Tracked(&mut seen), Tracked(&mut history));
    assert(sampled == draw.sampled && draw.before == before && draw.after_store == seen@);
    assert(draw.load.order == Ordering::Relaxed && draw.store.order == Ordering::Relaxed);
    assert(prior.hist().get(draw.load.timestamp) == Some((sampled, draw.load.message_view)));
    assert(history.hist().get(draw.store.timestamp) == Some((draw.inserted, draw.store.message_view)));
}

} // verus!
