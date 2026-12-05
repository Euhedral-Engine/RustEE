//! A chain whose recycle panics still reports its end, and a routed stage places its chain.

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

/// The CPU the routed-stage tests run on, so no test reads the host's topology.
const CPU: CpuInfo = CpuInfo {
    cpu: 3,
    core: 1,
    socket: 0,
};

fn fixed_cpu() -> Option<CpuInfo> {
    Some(CPU)
}

#[test]
fn a_routed_stage_stamps_its_policy_on_the_frame_it_advances() {
    let sink = TestSink::new();
    let mut manager = PipelineFrame::<i32>::builder()
        .fan_out(|value| value + 1)
        .fan_out_routed(RoutingPolicy::CacheLocal, |value| value * 2)
        .fan_in(|value| value - 1)
        .compose_reading(sink.clone(), |_| {}, false, switch(), fixed_cpu);
    let root = manager.get_or_create(1);
    let first_address = address(&root);
    assert_eq!(root.header().routing_policy(), RoutingPolicy::Anywhere);

    execute(root);
    let routed = sink.poll().unwrap();
    assert_eq!(routed.header().routing_policy(), RoutingPolicy::CacheLocal);
    assert_eq!(routed.header().origin(), Some(CPU), "origin");

    execute(routed);
    let ordered = sink.poll().unwrap();
    assert!(ordered.header().is_ordered());
    assert_eq!(ordered.header().routing_policy(), RoutingPolicy::Anywhere);
    execute_pipeline(ordered, &sink);

    let reused = manager.get_or_create(2);
    assert_eq!(address(&reused), first_address);
    assert_eq!(reused.header().routing_policy(), RoutingPolicy::Anywhere);
}

#[test]
fn a_reused_chain_starts_with_its_routed_first_stage_policy() {
    let sink = TestSink::new();
    let mut manager = PipelineFrame::<i32>::builder()
        .fan_out_routed(RoutingPolicy::CacheLocal, |value| value + 1)
        .compose_reading(sink.clone(), |_| {}, false, switch(), fixed_cpu);
    let root = manager.get_or_create(1);
    let first_address = address(&root);
    assert_eq!(root.header().routing_policy(), RoutingPolicy::CacheLocal);
    execute_pipeline(root, &sink);

    let reused = manager.get_or_create(2);
    assert_eq!(address(&reused), first_address);
    assert_eq!(reused.header().routing_policy(), RoutingPolicy::CacheLocal);
}
