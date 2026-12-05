use std::collections::HashSet;

use super::*;

fn book(n: u32) -> SpanBook {
    SpanBook::new(QueueId::next(), n)
}

#[test]
fn a_full_ring_is_busy_until_a_span_is_read() {
    let mut b = book(2);
    let (x, y) = (b.begin().unwrap(), b.begin().unwrap());
    assert_eq!(b.begin(), Err(GpuError::Busy));
    b.end(x).unwrap();
    assert_eq!(
        b.begin(),
        Err(GpuError::Busy),
        "closed and unread still holds its slot"
    );
    b.release(x).unwrap();
    assert!(b.begin().is_ok());
    assert_ne!(x.slot, y.slot);
}

#[test]
fn a_stale_or_foreign_span_is_refused() {
    let mut b = book(1);
    let a = b.begin().unwrap();
    b.end(a).unwrap();
    b.release(a).unwrap();
    assert!(b.closed(a).is_err(), "released: stale");
    assert!(b.release(a).is_err());
    let again = b.begin().unwrap();
    assert!(
        b.end(a).is_err(),
        "the old handle names the slot's earlier use"
    );
    assert!(b.end(again).is_ok());
    let mut other = book(1);
    assert!(other.end(again).is_err(), "another stream's");
}

#[test]
fn a_stream_without_spans_says_so() {
    let mut b = book(0);
    assert!(matches!(b.begin(), Err(GpuError::Invalid(_))));
}

#[test]
fn many_spans_acquire_release_exhaust_and_wrap_generation() {
    const COUNT: usize = 256;
    let mut b = book(COUNT as u32);

    // Exhaust all slots and verify every slot identity is unique.
    let mut live = Vec::with_capacity(COUNT);
    let mut seen_slots = HashSet::with_capacity(COUNT);
    for _ in 0..COUNT {
        let span = b.begin().unwrap();
        assert!(seen_slots.insert(span.slot()));
        live.push(span);
    }
    assert_eq!(b.begin(), Err(GpuError::Busy));

    // Release every other span (even indices), keeping odd slots live (some closed, some open).
    let mut released_slots = HashSet::new();
    for (i, &span) in live.iter().enumerate() {
        if i % 2 == 0 {
            b.end(span).unwrap();
            assert_eq!(b.closed(span).unwrap(), span.slot());
            b.release(span).unwrap();
            assert!(b.release(span).is_err(), "double release refused");
            released_slots.insert(span.slot());
        } else if i % 4 == 1 {
            b.end(span).unwrap();
        }
    }

    // Re-acquiring yields exactly the released slots with bumped generations, then exhausts.
    let mut reacquired = Vec::with_capacity(released_slots.len());
    let mut reacquired_slots = HashSet::with_capacity(released_slots.len());
    for _ in 0..released_slots.len() {
        let span = b.begin().unwrap();
        assert!(released_slots.contains(&span.slot()));
        assert!(reacquired_slots.insert(span.slot()));
        assert_eq!(span.generation, 1);
        reacquired.push(span);
    }
    assert_eq!(b.begin(), Err(GpuError::Busy));

    // Release everything (both remaining odd spans and reacquired even spans).
    for (i, &span) in live.iter().enumerate() {
        if i % 2 == 1 {
            b.release(span).unwrap();
        }
    }
    for span in reacquired {
        b.release(span).unwrap();
    }

    // Verify generation wraparound at u32::MAX -> 0 invalidates the old handle and reuses cleanly.
    let mut single = book(1);
    single.slots[0].1 = u32::MAX;
    let max_gen = single.begin().unwrap();
    assert_eq!(max_gen.generation, u32::MAX);
    single.end(max_gen).unwrap();
    single.release(max_gen).unwrap();
    let wrapped = single.begin().unwrap();
    assert_eq!(wrapped.slot(), 0);
    assert_eq!(wrapped.generation, 0);
    assert!(single.end(max_gen).is_err());
    assert!(single.release(max_gen).is_err());
    single.end(wrapped).unwrap();
    assert_eq!(single.closed(wrapped).unwrap(), 0);
    single.release(wrapped).unwrap();
}
