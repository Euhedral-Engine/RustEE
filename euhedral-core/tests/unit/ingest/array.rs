use super::*;
use crate::flow_control::testing::{TestReceiver, frame};

fn attached(ids: std::ops::Range<u64>) -> (ArrayIngestSink, Arc<TestReceiver>) {
    let sink = ArrayIngestSink::new(ids.map(frame));
    let receiver = TestReceiver::new();
    sink.delegate().add_downstream(receiver.clone());
    (sink, receiver)
}

#[test]
fn a_partial_request_leaves_the_batch_open_with_the_remaining_frames() {
    let (sink, receiver) = attached(0..5);
    let source = sink.delegate();
    assert!(receiver.upstream.lock().unwrap().is_some());
    source.request(2);
    assert_eq!(sink.remaining(), 3);
    assert!(!sink.is_complete());
}

#[test]
fn taking_the_last_frame_completes_the_sink() {
    let (sink, receiver) = attached(0..3);
    sink.delegate().request(10);
    assert_eq!(receiver.received(), [0, 1, 2]);
    assert!(sink.is_complete());
    assert!(receiver.is_completed());

    let (sink, receiver) = attached(0..3);
    let mut pulled = Vec::new();
    assert_eq!(
        sink.delegate()
            .pull(&mut |frame| pulled.push(frame), &mut |_| false, 3),
        3
    );
    assert!(sink.is_complete());
    assert!(receiver.is_completed());
}

#[test]
fn an_empty_sink_completes_on_first_demand() {
    let (sink, receiver) = attached(0..0);
    assert!(!sink.is_complete());
    sink.delegate().request(1);
    assert!(sink.is_complete());
    assert!(receiver.is_completed());
}

#[test]
fn completing_detaches_at_once() {
    let (sink, receiver) = attached(0..3);
    sink.complete();
    assert!(sink.is_complete());
    assert!(receiver.is_completed());
    sink.delegate().request(10);
    assert!(receiver.received().is_empty());
    assert_eq!(sink.remaining(), 3);
}
