use super::*;
use std::thread;

fn counters() -> Option<[u64; 4]> {
    FlowContext::with(|context| {
        context.map(|context| {
            [
                context.satisfied_request(),
                context.original_request(),
                context.satisfied_pull(),
                context.original_pull(),
            ]
        })
    })
}

#[test]
fn nested_calls_update_the_same_context() {
    thread::spawn(|| {
        FlowContext::initialize();
        FlowContext::with(|outer| {
            outer.unwrap().add_satisfied_pull(1);
            FlowContext::with(|inner| inner.unwrap().add_satisfied_pull(2));
            assert_eq!(outer.unwrap().satisfied_pull(), 3);
        });
    })
    .join()
    .unwrap();
}

#[test]
fn each_thread_has_its_own_context() {
    thread::spawn(|| {
        FlowContext::initialize();
        FlowContext::with(|context| context.unwrap().add_satisfied_request(9));
        thread::spawn(|| assert_eq!(counters(), None))
            .join()
            .unwrap();
        assert_eq!(counters(), Some([9, 0, 0, 0]));
    })
    .join()
    .unwrap();
}

#[test]
fn activating_a_cleared_context_starts_at_zero_after_nested_writes() {
    FlowContext::initialize();
    FlowContext::with(|outer| {
        let context = outer.unwrap();
        FlowContext::clear();
        context.add_satisfied_request(3);
        context.set_original_request(4);
        context.add_satisfied_pull(5);
        context.set_original_pull(6);
        assert_eq!(counters(), None);
        FlowContext::initialize();
        assert_eq!(counters(), Some([0; 4]));
    });
    FlowContext::clear();
}
