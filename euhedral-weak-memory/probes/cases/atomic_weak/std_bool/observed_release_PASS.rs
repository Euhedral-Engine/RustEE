// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::std_bool::{
    _VERUS_VERIFIED_load_bool, _VERUS_VERIFIED_new_bool, _VERUS_VERIFIED_store_bool, load_bool,
    new_bool, store_bool,
};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[verus_verify]
fn acquiring_the_published_message_imports_its_view(value: bool) {
    proof_decl! {
        let tracked mut point;
        let tracked mut writer;
        let ghost initial;
    }
    let atomic = {
        proof_with! { => (Tracked(point), Tracked(writer), Ghost(initial)) }
        new_bool(value)
    };
    proof_decl! {
        let ghost prior = point.hist();
        let tracked mut reader = ViewSeen::new();
        let ghost write;
        let ghost read;
    }
    {
        proof_with! { Tracked(&mut writer), Tracked(&mut point) => Ghost(write) }
        store_bool(&atomic, value, Ordering::Release);
    }
    let seen = {
        proof_with! { Tracked(&mut reader), Tracked(&point) => Ghost(read) }
        load_bool(&atomic, Ordering::Acquire)
    };
    proof! {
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
        if read.timestamp == write.timestamp {
            assert(read.message_view == write.message_view);
            assert(reader@.contains(writer@));
        }
    }
}
