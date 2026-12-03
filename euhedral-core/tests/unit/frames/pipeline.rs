//! A chain whose recycle panics still reports its end.

use super::*;

struct Bomb;

impl Drop for Bomb {
    fn drop(&mut self) {
        panic!("payload drop panicked");
    }
}

#[test]
fn a_panicking_payload_drop_still_reports_the_end() {
    let sink = TestSink::new();
    let mut manager = PipelineFrame::<Bomb>::builder()
        .filter_output(|_| false)
        .compose_fanned_out(sink.clone(), drop, switch());
    let mut root = manager.get_or_create(Bomb);
    let outcome = reusable_slot(&mut SinglePool::new());
    let completions = Arc::new(AtomicUsize::new(0));
    let counter = completions.clone();
    root.report_to(
        Some(outcome.clone()),
        Arc::new(move || {
            counter.fetch_add(1, Ordering::Relaxed);
        }),
    );
    run(root.into_box());
    let status = outcome.take().map(|outcome| outcome.status());
    let count = completions.load(Ordering::Relaxed);
    assert_eq!(
        (status, count),
        (Some(Status::Filtered), 1),
        "status, completions"
    );
}
