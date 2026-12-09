use crate::GraphHold;
use crate::fake::FakeGpu;

#[cfg(debug_assertions)]
use super::test_support::Library;
use super::test_support::{Calls, KEY, body, rig, word};
use super::*;

/// A hit replayed as recorded launches the graph: in a release build the body is not called at all; with debug
/// assertions it is called once, to check the promise.
#[test]
fn a_hit_replayed_as_recorded_runs_no_pass_of_the_body() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, _>::new();
    cache.set_replay_as_recorded(true);
    let mut hold = GraphHold::new();
    let mut b = Calls {
        inner: body(&kernel, at, 2, 10),
        calls: 0,
    };
    assert_eq!(
        cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
        Ran::Recorded
    ); // +20
    let after_record = b.calls;
    for _ in 0..3 {
        assert_eq!(
            cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
            Ran::Replayed
        ); // +20
    }
    let passes = b.calls - after_record;
    if cfg!(debug_assertions) {
        assert_eq!(passes, 3, "debug builds check each hit with one pass");
    } else {
        assert_eq!(passes, 0, "release builds run no pass");
    }
    gpu.run_until_idle();
    assert_eq!(word(&gpu, at), 80, "the recording ran four times");
    assert_eq!(cache.stats().replays, 3);
}

/// With the option off a hit runs the update pass, which applies the new arguments.
#[test]
fn with_the_option_off_a_hit_runs_the_pass_and_applies_new_arguments() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, _>::new();
    let mut hold = GraphHold::new();
    let mut b = Calls {
        inner: body(&kernel, at, 1, 10),
        calls: 0,
    };
    cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(); // +10
    let after_record = b.calls;
    b.inner.by = 1;
    assert_eq!(
        cache.run(&gpu, &lane, KEY, &mut b, &mut hold).unwrap(),
        Ran::Replayed
    ); // +1
    assert_eq!(b.calls - after_record, 1);
    gpu.run_until_idle();
    assert_eq!(word(&gpu, at), 11);
}

/// A key that hides a changed argument is caught on the hit in a build with debug assertions.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "the key does not cover every argument")]
fn a_hit_replayed_as_recorded_panics_when_the_key_hides_a_changed_argument() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, _>::new();
    cache.set_replay_as_recorded(true);
    let mut hold = GraphHold::new();
    let mut b = body(&kernel, at, 2, 10);
    cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
    b.by = 11;
    let _ = cache.run(&gpu, &lane, KEY, &mut b, &mut hold);
}

/// A hit whose body now does library work is caught in a build with debug assertions.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "asks for a library stream")]
fn a_hit_replayed_as_recorded_panics_when_the_body_now_asks_for_a_library_stream() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, _>::new();
    cache.set_replay_as_recorded(true);
    let mut hold = GraphHold::new();
    let mut b = Library {
        inner: body(&kernel, at, 2, 10),
        library: false,
    };
    cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
    b.library = true;
    let _ = cache.run(&gpu, &lane, KEY, &mut b, &mut hold);
}

/// The same for a changed shape.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "the key does not cover the shape")]
fn a_hit_replayed_as_recorded_panics_when_the_key_hides_a_changed_shape() {
    let (gpu, lane, kernel, at) = rig();
    let cache = SharedGraphCache::<FakeGpu, _>::new();
    cache.set_replay_as_recorded(true);
    let mut hold = GraphHold::new();
    let mut b = body(&kernel, at, 2, 10);
    cache.warm(&gpu, &lane, KEY, &mut b, &mut hold).unwrap();
    b.launches = 3;
    let _ = cache.run(&gpu, &lane, KEY, &mut b, &mut hold);
}
