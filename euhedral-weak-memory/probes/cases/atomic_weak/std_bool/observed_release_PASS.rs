// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::{load_bool, new_bool, store_bool};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

fn acquiring_the_published_message_imports_its_view(value: bool) {
    let (atomic, (Tracked(mut point), Tracked(mut writer), Ghost(initial))) = new_bool(value);
    let ghost prior = point.hist();
    let tracked mut reader = ViewSeen::new();
    let (_, Ghost(write)) =
        store_bool(&atomic, value, Ordering::Release, Tracked(&mut writer), Tracked(&mut point));
    let (seen, Ghost(read)) =
        load_bool(&atomic, Ordering::Acquire, Tracked(&mut reader), Tracked(&point));
    assert(point.loc() == atomic.loc());
    assert(write.order == Ordering::Release && read.order == Ordering::Acquire);
    assert(write.timestamp != initial);
    assert(point.hist().get(read.timestamp) == Some((seen, read.message_view)));
    assert(point.hist().get(write.timestamp) == Some((value, writer@)));
    assert(seen == value) by {
        if read.timestamp != write.timestamp {
            assert(prior.contains_timestamp(read.timestamp));
            assert(read.timestamp == initial);
            assert(point.hist().get(initial) == prior.get(initial));
        }
    }
    proof {
        if read.timestamp == write.timestamp {
            assert(read.message_view == write.message_view);
            assert(reader@.contains(writer@));
        }
    }
}

} // verus!
