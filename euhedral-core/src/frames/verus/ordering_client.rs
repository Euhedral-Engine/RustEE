// verus: proven

use crate::frame_ordering::{
    SeedDraw, SwitchRead, SwitchWrite, ViewSeen, acquire_observes_release, draw_seed, new_seed,
    new_stopped_switch, sample_liveness, stop_shared,
};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::AtomicBool;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakU64};
use vstd::prelude::*;

verus! {

proof fn switch_visibility_tracks_the_observed_release(
    init: (AtomicBool, (Tracked<AtomicPointsTo<bool>>, Tracked<ViewSeen>, Ghost<nat>)),
    writer: &&mut ViewSeen,
    reader: &&mut ViewSeen,
    authority: &&mut Option<AtomicPointsTo<bool>>,
    point: &AtomicPointsTo<bool>,
    written: ((), Ghost<Option<SwitchWrite>>),
    sampled: (bool, Ghost<Option<SwitchRead>>),
    same_thread: bool,
)
    requires
        call_ensures(new_stopped_switch, (), init),
        mut_ref_current(*writer) == init.1.1@,
        mut_ref_current(*authority) == Some(init.1.0@),
        call_ensures(stop_shared, (Some(&init.0), Tracked(*writer), Tracked(*authority)), written),
        mut_ref_future(*authority) == Some(*point),
        call_ensures(sample_liveness, (Some(&init.0), Tracked(*reader), Tracked(Some(point))), sampled),
        same_thread ==> mut_ref_current(*reader) == mut_ref_future(*writer),
{
    assert(call_requires(new_stopped_switch, ()));
    assert(call_requires(stop_shared, (Some(&init.0), Tracked(*writer), Tracked(*authority))));
    assert(call_requires(sample_liveness, (Some(&init.0), Tracked(*reader), Tracked(Some(point)))));
    let release = written.1@.unwrap();
    let acquire = sampled.1@.unwrap();
    let first = init.1.2@;
    let initial = init.1.0@.hist();
    assert(acquire.load.order == Ordering::Acquire && release.store.order == Ordering::Release);
    assert(acquire.location == release.location && acquire.stopped == !sampled.0);
    assert(first < release.store.timestamp);
    if same_thread {
        let observed = acquire.load.timestamp;
        assert(observed >= release.store.timestamp);
        assert(point.hist() == initial.insert(release.store.timestamp, true, release.store.message_view));
        assert(point.hist().get(observed).is_some());
        assert(point.hist().contains_timestamp(observed));
        if observed != release.store.timestamp {
            assert(initial.get(observed) == point.hist().get(observed));
            assert(initial.contains_timestamp(observed));
            assert(observed == first);
        }
        assert(observed == release.store.timestamp);
    }
    if acquire.load.timestamp == release.store.timestamp {
        acquire_observes_release(acquire, release, *point);
        assert(mut_ref_future(*reader)@.contains(mut_ref_future(*writer)@));
    }
}

proof fn sampling_a_missing_switch_preserves_the_view(
    view: &&mut ViewSeen,
    sampled: (bool, Ghost<Option<SwitchRead>>),
)
    requires
        call_ensures(sample_liveness, (None, Tracked(*view), Tracked(None)), sampled),
{
    assert(call_requires(sample_liveness, (None, Tracked(*view), Tracked(None))));
    assert(sampled.0 && sampled.1@.is_none());
    assert(mut_ref_future(*view)@ == mut_ref_current(*view)@);
}

proof fn stopping_a_missing_switch_preserves_view_and_history(
    view: &&mut ViewSeen,
    history: &&mut Option<AtomicPointsTo<bool>>,
    written: ((), Ghost<Option<SwitchWrite>>),
)
    requires
        call_ensures(stop_shared, (None, Tracked(*view), Tracked(*history)), written),
{
    assert(call_requires(stop_shared, (None, Tracked(*view), Tracked(*history))));
    assert(written.1@.is_none());
    assert(mut_ref_future(*history) == mut_ref_current(*history));
    assert(mut_ref_future(*view)@ == mut_ref_current(*view)@);
}

proof fn seeds_report_separate_relaxed_operations(
    initial: u64,
    span: u64,
    init: (PAtomicWeakU64, Tracked<AtomicPointsTo<u64>>, Tracked<ViewSeen>, Ghost<nat>),
    view: &&mut ViewSeen,
    history: &&mut AtomicPointsTo<u64>,
    sampled: (u64, Ghost<SeedDraw>),
)
    requires
        call_ensures(new_seed, (initial,), init),
        mut_ref_current(*view) == init.2@,
        mut_ref_current(*history) == init.1@,
        call_ensures(draw_seed, (&init.0, span, Tracked(*view), Tracked(*history)), sampled),
{
    assert(call_requires(new_seed, (initial,)));
    assert(call_requires(draw_seed, (&init.0, span, Tracked(*view), Tracked(*history))));
    let draw = sampled.1@;
    let before = mut_ref_current(*history);
    let after = mut_ref_future(*history);
    assert(draw.location == before.loc() && draw.location == after.loc());
    assert(sampled.0 == draw.sampled && draw.before == mut_ref_current(*view)@);
    assert(draw.after_store == mut_ref_future(*view)@);
    assert(draw.load.order == Ordering::Relaxed && draw.store.order == Ordering::Relaxed);
    assert(before.hist().get(draw.load.timestamp) == Some((sampled.0, draw.load.message_view)));
    assert(after.hist().get(draw.store.timestamp) == Some((draw.inserted, draw.store.message_view)));
    assert(draw.inserted as int == (sampled.0 as int + span as int) % 0x1_0000_0000_0000_0000);
}

} // verus!
