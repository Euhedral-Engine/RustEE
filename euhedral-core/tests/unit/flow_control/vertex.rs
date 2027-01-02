use super::*;
use crate::flow_control::testing::{
    DelegatingWrapper, Fates, LifecycleCounts, LifecycleFrame, TestReceiver, Tracked, frame,
};
use crate::flow_control::{LatticeHotSource, RoutingPolicy};
use crate::frames::BenchmarkFrame;
use crate::generics::{DownstreamSlot, LatticeTerminal, SourceCell};
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hardware_utils::util::CpuSet;
use std::sync::atomic::AtomicUsize;
use std::sync::mpsc;
use std::sync::{Barrier, Mutex};
use std::thread;
use std::time::Duration;

impl LatticeVertex {
    /// The current generation, held by the caller: it keeps the generation's downstreams open until it drops.
    pub(crate) fn hold_routing(&self) -> Arc<RoutingState> {
        self.edge
            .registry()
            .cell_value(&self.core.routing)
            .expect("a vertex has a routing generation")
    }
}

fn registry() -> Arc<UpstreamRegistry> {
    UpstreamRegistry::with_topology(4, CpuSet::new())
}

fn receiving_edge(registry: &Arc<UpstreamRegistry>) -> (Arc<LatticeEdge>, Arc<TestReceiver>) {
    let edge = LatticeEdge::new(registry, Arc::new(AtomicBool::new(false)));
    let receiver = TestReceiver::new();
    edge.add_downstream(receiver.clone());
    (edge, receiver)
}

fn node(edge: &Arc<LatticeEdge>) -> Option<Arc<dyn LatticeNode>> {
    Some(edge.clone())
}

/// Maps `active` while draining, as the caller of a remap must.
fn map(vertex: &LatticeVertex, active: &[usize], handles: &[Option<Arc<dyn LatticeNode>>]) -> bool {
    vertex.set_drain(true);
    let mapped = vertex.set_downstream_mapping(active, handles);
    vertex.set_drain(false);
    mapped
}

/// A frame with `id` whose routing hash is `hash`.
fn routed(id: u64, hash: u64) -> FrameBox {
    let mut frame = BenchmarkFrame::new(id, None);
    frame.header_mut().set_routing_hash(hash);
    frame.into_box()
}

fn same(a: &Arc<dyn LatticeNode>, b: &Arc<LatticeEdge>) -> bool {
    std::ptr::eq(a.edge(), &**b)
}

/// A source that only pushes when the test tells it to.
#[derive(Default)]
struct DeferredSource {
    downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
    requested: AtomicU64,
    complete: AtomicBool,
    panics: AtomicBool,
}

impl DeferredSource {
    fn emit(&self, frame: FrameBox) {
        let downstream = self.downstream.lock().unwrap().clone().unwrap();
        downstream.push(frame);
    }
}

impl LatticeSource for DeferredSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        *self.downstream.lock().unwrap() = Some(downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        assert!(!self.panics.load(Ordering::Relaxed), "the source broke");
        0
    }

    fn request(&self, demand: u64) {
        assert!(!self.panics.load(Ordering::Relaxed), "the source broke");
        self.requested.fetch_add(demand, Ordering::Relaxed);
    }

    fn complete(&self) {
        self.complete.store(true, Ordering::Release);
    }

    fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

#[test]
fn a_new_vertex_routes_nowhere() {
    let vertex = LatticeVertex::new(&registry(), "fresh", 4);
    assert_eq!(vertex.downstream_count(), 4);
    assert_eq!(vertex.name(), "fresh");
    assert!(vertex.hold_routing().is_empty());
    assert!((0..4).all(|id| vertex.active_downstream_index(id).is_none()));
}

#[test]
fn the_drain_flag_is_shared_with_the_edge() {
    let vertex = LatticeVertex::new(&registry(), "drain", 1);
    vertex.set_drain(true);
    assert!(vertex.edge().drain_flag().load(Ordering::Acquire));
    vertex.set_drain(false);
    assert!(!vertex.edge().drain_flag().load(Ordering::Acquire));
}

#[test]
fn a_mapping_activates_downstreams_and_adopts_them() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "map", 4);
    let (first, _) = receiving_edge(&registry);
    let (second, _) = receiving_edge(&registry);

    assert!(map(
        &vertex,
        &[2, 0],
        &[node(&first), None, node(&second), None]
    ));

    assert!(same(&vertex.downstream(0).unwrap(), &first));
    assert!(same(&vertex.downstream(2).unwrap(), &second));
    assert!(vertex.downstream(1).is_none());
    assert_eq!(vertex.hold_routing().mappings(), [0, 2]);
    assert_eq!(vertex.active_downstream_index(0), Some(0));
    assert_eq!(vertex.active_downstream_index(2), Some(1));
    assert_eq!(vertex.active_downstream_index(9), None);
    let parent = first.parent().unwrap();
    assert!(std::ptr::eq(parent.edge(), vertex.edge()));
    assert!(std::ptr::eq(second.parent().unwrap().edge(), vertex.edge()));
}

#[test]
fn mapping_needs_a_drained_open_vertex_and_valid_handles() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "invalid", 2);
    let (edge, _) = receiving_edge(&registry);

    assert!(
        !vertex.set_downstream_mapping(&[0], &[node(&edge)]),
        "not draining"
    );
    vertex.set_drain(true);
    assert!(
        !vertex.set_downstream_mapping(&[2], &[node(&edge), None, node(&edge)]),
        "past the slots"
    );
    assert!(
        !vertex.set_downstream_mapping(&[1], &[node(&edge)]),
        "no handle for the id"
    );
    assert!(
        !vertex.set_downstream_mapping(&[1], &[node(&edge), None]),
        "an empty handle"
    );
    assert!(vertex.hold_routing().is_empty());
    assert!(edge.parent().is_none(), "a refused mapping changes nothing");

    vertex.close();
    assert!(
        !vertex.set_downstream_mapping(&[0], &[node(&edge)]),
        "closed"
    );
}

#[test]
#[should_panic(expected = "share one upstream registry")]
fn mapping_a_handle_of_another_registry_panics() {
    let vertex = LatticeVertex::new(&registry(), "foreign", 1);
    let (edge, _) = receiving_edge(&registry());
    map(&vertex, &[0], &[node(&edge)]);
}

#[test]
fn a_refused_second_routing_parent_leaves_both_mappings_unchanged() {
    let registry = registry();
    let first = LatticeVertex::new(&registry, "first-parent", 1);
    let second = LatticeVertex::new(&registry, "second-parent", 2);
    let (shared, receiver) = receiving_edge(&registry);
    let (fresh, _) = receiving_edge(&registry);
    assert!(map(&first, &[0], &[node(&shared)]));

    assert!(!map(&second, &[0, 1], &[node(&fresh), node(&shared)]));
    assert!(second.hold_routing().is_empty());
    assert!(fresh.parent().is_none());
    first.push(frame(1));
    assert_eq!(receiver.received(), [1]);
    assert!(map(&second, &[0], &[node(&fresh)]));
}

#[test]
fn a_retired_edge_cannot_be_mapped_again() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "retired-edge", 1);
    let (child, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    assert!(map(&vertex, &[], &[]));

    assert!(!map(&vertex, &[0], &[node(&child)]));
    assert!(vertex.hold_routing().is_empty());
}

#[test]
fn a_remap_closes_downstreams_it_drops() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "remap", 4);
    let (kept, kept_receiver) = receiving_edge(&registry);
    let (dropped, dropped_receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0, 1], &[node(&kept), node(&dropped)]));

    assert!(map(&vertex, &[0], &[node(&kept)]));

    assert!(dropped.is_closed());
    assert!(dropped_receiver.is_completed());
    assert!(!kept.is_closed());
    assert!(!kept_receiver.is_completed());
    assert!(vertex.downstream(1).is_none());

    assert!(map(&vertex, &[], &[]));
    assert!(kept.is_closed());
}

#[test]
fn frames_route_by_hash() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "route", 4);
    let (low, low_receiver) = receiving_edge(&registry);
    let (high, high_receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0, 1], &[node(&low), node(&high)]));

    vertex.push(routed(1, 0));
    vertex.push(routed(2, u64::MAX));

    assert_eq!(low_receiver.received(), [1]);
    assert_eq!(high_receiver.received(), [2]);
}

#[test]
fn a_custom_routing_function_sees_the_generation() {
    let registry = registry();
    let vertex = LatticeVertex::with_routing(&registry, "custom", 3, |frame, state| {
        let wanted = frame.header().id_hash() as usize;
        state.active_index(wanted).unwrap_or(0)
    });
    let (first, first_receiver) = receiving_edge(&registry);
    let (second, second_receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0, 2], &[node(&first), None, node(&second)]));

    vertex.push(frame(2));
    vertex.push(frame(1));

    assert_eq!(second_receiver.received(), [2]);
    assert_eq!(first_receiver.received(), [1]);
}

#[test]
#[should_panic(expected = "the routing function chose index 5")]
fn an_out_of_range_route_panics() {
    let registry = registry();
    let vertex = LatticeVertex::with_routing(&registry, "broken", 1, |_, _| 5);
    let (edge, _) = receiving_edge(&registry);
    map(&vertex, &[0], &[node(&edge)]);
    vertex.push(frame(1));
}

#[test]
fn a_frame_without_an_active_downstream_is_refused_or_dropped_plainly() {
    let vertex = LatticeVertex::new(&registry(), "empty", 1);
    let counts = Arc::new(LifecycleCounts::default());

    let refused = vertex
        .try_push(LifecycleFrame::new(1, &counts))
        .unwrap_err();
    assert_eq!(refused.header().id_hash(), 1);
    assert_eq!(
        counts.snapshot(),
        (0, 0, 0, 0, 0),
        "try_push refuses untouched"
    );
    vertex.push(refused);
    vertex.push(LifecycleFrame::killed(2, &counts));

    counts.assert_plainly_dropped(2);
}

#[test]
fn errors_reach_every_active_downstream_once() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "errors", 3);
    let (first, first_receiver) = receiving_edge(&registry);
    let (second, second_receiver) = receiving_edge(&registry);
    assert!(map(
        &vertex,
        &[0, 1, 2],
        &[node(&first), node(&second), node(&first)]
    ));

    vertex.on_error("boom".into());

    assert_eq!(first_receiver.errors(), ["boom"]);
    assert_eq!(second_receiver.errors(), ["boom"]);

    assert!(map(&vertex, &[1], &[None, node(&second)]));
    vertex.on_error("alone".into());
    assert_eq!(second_receiver.errors(), ["boom", "alone"]);
}

#[test]
fn closing_closes_every_downstream_and_unmaps_them() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "close", 2);
    let (first, first_receiver) = receiving_edge(&registry);
    let (second, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0, 1], &[node(&first), node(&second)]));

    vertex.close();

    assert!(vertex.is_closed());
    assert!(vertex.edge().is_edge_closed());
    assert!(first.is_closed());
    assert!(second.is_closed());
    assert!(first_receiver.is_completed());
    assert_eq!(vertex.active_downstream_index(0), None);
    assert_eq!(vertex.active_downstream_index(1), None);
    let counts = Arc::new(LifecycleCounts::default());
    vertex.push(LifecycleFrame::new(1, &counts));
    vertex.push(LifecycleFrame::killed(2, &counts));
    counts.assert_plainly_dropped(2);
    vertex.on_error("after close".into());
    assert!(first_receiver.errors().is_empty());
}

#[test]
fn a_shared_downstream_is_closed_once_no_generation_uses_it() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "shared", 2);
    let (shared, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0, 1], &[node(&shared), node(&shared)]));
    assert!(map(&vertex, &[1], &[None, node(&shared)]));
    assert!(!shared.is_closed());

    assert!(map(&vertex, &[], &[]));

    assert!(shared.is_closed());
    assert!(receiver.is_completed());
}

#[test]
fn a_vertex_goes_below_an_upstream_node() {
    let registry = registry();
    let upstream = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    let vertex = LatticeVertex::new(&registry, "below", 1);
    let (downstream, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&downstream)]));

    vertex.add_upstream_node(&*upstream).unwrap();

    assert!(std::ptr::eq(
        vertex.edge().parent().unwrap().edge(),
        &*upstream
    ));
    assert!(
        std::ptr::eq(downstream.parent().unwrap().edge(), vertex.edge()),
        "the vertex keeps its own downstreams"
    );
    upstream.push(frame(4));
    assert_eq!(receiver.received(), [4]);

    vertex.close();
    assert_eq!(vertex.add_upstream_node(&*upstream), Err(LatticeClosed));
}

#[test]
fn demand_through_a_vertex_climbs_to_its_parent() {
    let registry = registry();
    registry.register();
    let upstream = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    let vertex = LatticeVertex::new(&registry, "climb", 1);
    vertex.add_upstream_node(&*upstream).unwrap();
    let source = Arc::new(DeferredSource::default());
    vertex.ingest(source.clone()).unwrap();

    vertex.edge().request(3);
    assert_eq!(source.requested.load(Ordering::Relaxed), 3);

    upstream.drain_flag().store(true, Ordering::Release);
    vertex.edge().request(3);
    assert_eq!(vertex.edge().pull(&mut |_| {}, &mut |_| false, 3), 0);
    assert_eq!(
        source.requested.load(Ordering::Relaxed),
        3,
        "a draining parent stops it"
    );
}

#[test]
fn ingesting_attaches_the_source_once() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "ingest", 1);
    let source = Arc::new(LatticeHotSource::new());

    let interceptor = vertex.ingest(source.clone()).unwrap();

    let upstream: Arc<dyn LatticeSource> = source.clone();
    assert!(interceptor.has_upstream(&upstream));
    assert_eq!(
        registry.upstream_handle_count(),
        1,
        "the source attached itself too"
    );
    assert!(!interceptor.is_complete());

    source.complete();
    assert!(interceptor.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn ingested_sources_take_registration_order() {
    let vertex = LatticeVertex::new(&registry(), "order", 1);
    let first = vertex.ingest(Arc::new(DeferredSource::default())).unwrap();
    let second = vertex.ingest(Arc::new(DeferredSource::default())).unwrap();
    assert_eq!(first.sequence(), 0);
    assert_eq!(second.sequence(), 1);
}

#[test]
fn a_closed_vertex_completes_what_it_is_given() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "closed", 1);
    vertex.close();
    let source = Arc::new(DeferredSource::default());

    assert_eq!(
        vertex.ingest(source.clone()).err(),
        Some(IngestError::Closed)
    );
    assert_eq!(IngestError::from(LatticeClosed), IngestError::Closed);
    assert_eq!(IngestError::Closed.to_string(), "the vertex is closed");
    assert_eq!(
        IngestError::SourceRefused.to_string(),
        "the source attached a different upstream during registration"
    );
    assert!(IngestError::Closed.source().is_none());
    assert!(IngestError::SourceRefused.source().is_none());

    assert!(source.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn an_interceptor_takes_one_source() {
    let vertex = LatticeVertex::new(&registry(), "one", 1);
    let first = Arc::new(DeferredSource::default());
    let interceptor = vertex.ingest(first.clone()).unwrap();
    let second = Arc::new(DeferredSource::default());

    interceptor.add_upstream(second.clone());

    assert!(second.is_complete());
    assert!(!first.is_complete());
    let upstream: Arc<dyn LatticeSource> = first;
    assert!(interceptor.has_upstream(&upstream));
    let other: Arc<dyn LatticeSource> = second;
    assert!(!interceptor.has_upstream(&other));
}

#[test]
fn an_interceptor_routes_what_its_source_pushes() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "push", 1);
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    let source = Arc::new(DeferredSource::default());
    vertex.ingest(source.clone()).unwrap();

    source.emit(frame(6));

    assert_eq!(receiver.received(), [6]);
}

struct CompletingDuringAttach {
    registry: Arc<UpstreamRegistry>,
    live_count: AtomicU64,
}

impl LatticeSource for CompletingDuringAttach {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        downstream.on_complete();
        self.live_count
            .store(self.registry.upstream_handle_count(), Ordering::Release);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, _demand: u64) {}

    fn complete(&self) {}

    fn is_complete(&self) -> bool {
        true
    }
}

#[test]
fn synchronous_completion_during_attachment_preserves_other_live_handles() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "attach-completion", 1);
    let live = vertex.ingest(Arc::new(DeferredSource::default())).unwrap();
    let source = Arc::new(CompletingDuringAttach {
        registry: registry.clone(),
        live_count: AtomicU64::new(0),
    });

    let complete = vertex.ingest(source.clone()).unwrap();
    assert!(complete.is_complete());
    assert_eq!(source.live_count.load(Ordering::Acquire), 1);
    assert_eq!(registry.upstream_handle_count(), 1);

    live.complete();
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn completing_an_interceptor_completes_its_source() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "cancel", 1);
    let source = Arc::new(DeferredSource::default());
    let interceptor = vertex.ingest(source.clone()).unwrap();

    interceptor.complete();
    interceptor.complete();

    assert!(source.is_complete());
    assert!(interceptor.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn completion_and_errors_from_the_source_complete_the_interceptor() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "complete", 1);
    let completing = vertex.ingest(Arc::new(DeferredSource::default())).unwrap();
    let failing = vertex.ingest(Arc::new(DeferredSource::default())).unwrap();
    assert_eq!(registry.upstream_handle_count(), 2);

    completing.on_complete();
    failing.on_error("broken".into());
    failing.on_complete();

    assert!(completing.is_complete());
    assert!(failing.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn an_interceptor_is_serviced_only_under_its_lock() {
    let vertex = LatticeVertex::new(&registry(), "lock", 1);
    let source = Arc::new(DeferredSource::default());
    let interceptor = vertex.ingest(source.clone()).unwrap();
    let pull = |interceptor: &UpstreamInterceptor, claim: &mut Claim, demand| {
        interceptor.pull(claim, &mut |_| {}, &mut |_| false, demand)
    };

    let mut claim = interceptor.try_acquire().expect("the handle is free");
    assert!(interceptor.try_acquire().is_none(), "one claim at a time");
    assert_eq!(pull(&interceptor, &mut claim, 1), Some(0));
    assert_eq!(pull(&interceptor, &mut claim, 0), None);
    interceptor.request(&mut claim, 0);
    interceptor.request(&mut claim, 2);
    assert_eq!(source.requested.load(Ordering::Relaxed), 2);

    vertex.set_drain(true);
    assert_eq!(pull(&interceptor, &mut claim, 1), None);
    interceptor.request(&mut claim, 2);
    assert_eq!(source.requested.load(Ordering::Relaxed), 2);
    vertex.set_drain(false);

    interceptor.release(claim);
    assert!(given_back(&interceptor));
}

#[test]
fn a_panicking_source_completes_its_interceptor() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "panic", 1);
    let pulled = Arc::new(DeferredSource::default());
    let requested = Arc::new(DeferredSource::default());
    let pulling = vertex.ingest(pulled.clone()).unwrap();
    let requesting = vertex.ingest(requested.clone()).unwrap();
    pulled.panics.store(true, Ordering::Relaxed);
    requested.panics.store(true, Ordering::Relaxed);
    let mut pulling_claim = pulling.try_acquire().unwrap();
    let mut requesting_claim = requesting.try_acquire().unwrap();

    assert_eq!(
        pulling.pull(&mut pulling_claim, &mut |_| {}, &mut |_| false, 1),
        None
    );
    requesting.request(&mut requesting_claim, 1);

    // The source is completed once the worker lets the interceptor go.
    assert!(pulling.is_complete() && requesting.is_complete());
    assert!(!pulled.is_complete() && !requested.is_complete());
    pulling.release(pulling_claim);
    requesting.release(requesting_claim);

    assert!(pulling.is_complete() && pulled.is_complete());
    assert!(requesting.is_complete() && requested.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn workers_service_ingested_sources() {
    let registry = registry();
    registry.register();
    let vertex = LatticeVertex::new(&registry, "workers", 1);
    let source = Arc::new(DeferredSource::default());
    vertex.ingest(source.clone()).unwrap();

    vertex.edge().request(5);

    assert_eq!(source.requested.load(Ordering::Relaxed), 5);
}

#[test]
fn a_held_generation_keeps_its_downstreams_open() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "snapshot", 5);
    let edges: Vec<_> = (0..5).map(|_| receiving_edge(&registry).0).collect();
    let handles: Vec<_> = edges.iter().map(node).collect();
    assert!(map(&vertex, &[1, 4], &handles));
    let previous = vertex.hold_routing();
    assert_eq!(previous.mappings(), [1, 4]);

    assert!(map(&vertex, &[2, 4], &handles));
    let current = vertex.hold_routing();

    assert!(!ptr::eq(&*previous, &*current));
    assert_eq!(current.mappings(), [2, 4]);
    assert_eq!(current.active_index(1), None);
    assert_eq!(current.active_index(2), Some(0));
    assert_eq!(current.active_index(4), Some(1));
    assert_eq!(
        previous.mappings(),
        [1, 4],
        "a published generation never changes"
    );
    assert_eq!(previous.active_index(1), Some(0));
    assert!(
        !edges[1].is_closed(),
        "the held generation still routes to it"
    );

    drop(previous);
    assert!(edges[1].is_closed());
    assert!(!edges[4].is_closed());
}

#[test]
fn a_quiesced_remap_routes_later_frames_to_the_new_generation() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "handoff", 3);
    let (retired, retired_receiver) = receiving_edge(&registry);
    let (replacement, replacement_receiver) = receiving_edge(&registry);
    let handles = [None, node(&retired), node(&replacement)];
    assert!(map(&vertex, &[1], &handles));

    let (delivered, delivered_rx) = mpsc::channel();
    let (remapped, remapped_rx) = mpsc::channel::<()>();
    let producer = {
        let vertex = vertex.clone();
        thread::spawn(move || {
            vertex.push(frame(1));
            delivered.send(()).unwrap();
            remapped_rx.recv().unwrap();
            vertex.push(frame(2));
        })
    };
    delivered_rx.recv().unwrap();
    assert_eq!(retired_receiver.received(), [1]);

    assert!(map(&vertex, &[2], &handles));
    assert!(retired.is_closed());
    assert!(retired_receiver.is_completed());
    remapped.send(()).unwrap();
    producer.join().unwrap();

    assert_eq!(retired_receiver.received(), [1]);
    assert_eq!(replacement_receiver.received(), [2]);
}

#[test]
fn a_push_after_a_remap_uses_the_live_generation() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "asynchronous", 1);
    let (retired, retired_receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&retired)]));
    let source = Arc::new(DeferredSource::default());
    vertex.ingest(source.clone()).unwrap();

    let (replacement, replacement_receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&replacement)]));
    let emitter = source.clone();
    thread::spawn(move || emitter.emit(frame(3)))
        .join()
        .unwrap();

    assert!(retired.is_closed());
    assert!(retired_receiver.received().is_empty());
    assert_eq!(replacement_receiver.received(), [3]);
}

#[test]
fn a_push_after_an_empty_remap_drops_plainly_on_the_producer_thread() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "asynchronous-empty", 1);
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    let source = Arc::new(DeferredSource::default());
    vertex.ingest(source.clone()).unwrap();
    assert!(map(&vertex, &[], &[node(&edge)]));

    let counts = Arc::new(LifecycleCounts::default());
    let (emitter, frame) = (source.clone(), LifecycleFrame::new(5, &counts));
    thread::spawn(move || emitter.emit(frame)).join().unwrap();

    assert!(edge.is_closed());
    assert!(receiver.received().is_empty());
    counts.assert_plainly_dropped(1);
}

#[test]
fn pushes_racing_remaps_always_reach_an_open_downstream() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "race", 1);
    let generations: Vec<_> = (0..2).map(|_| receiving_edge(&registry)).collect();
    let fates = Fates::default();
    let stop = Arc::new(AtomicBool::new(false));
    let mut current = 0;
    assert!(map(&vertex, &[0], &[node(&generations[current].0)]));

    let producers: Vec<_> = (0..2)
        .map(|producer| {
            let (vertex, fates, stop) = (vertex.clone(), fates.clone(), stop.clone());
            thread::spawn(move || {
                // A pusher reads the routing from a view of its own.
                vertex.edge().registry().register_reader();
                let mut sent = 0;
                while !stop.load(Ordering::Acquire) {
                    vertex.push(Tracked::new(producer * 1_000_000 + sent, &fates));
                    sent += 1;
                }
                sent
            })
        })
        .collect();

    let mut remaps = Vec::new();
    for _ in 0..200 {
        let (edge, receiver) = receiving_edge(&registry);
        vertex.set_drain(true);
        assert!(vertex.set_downstream_mapping(&[0], &[node(&edge)]));
        vertex.set_drain(false);
        remaps.push((edge, receiver));
        current += 1;
    }
    stop.store(true, Ordering::Release);
    let sent: u64 = producers
        .into_iter()
        .map(|producer| producer.join().unwrap())
        .sum();
    let delivered: usize = generations
        .iter()
        .chain(&remaps)
        .map(|(_, receiver)| receiver.received().len())
        .sum();
    assert!(fates.lock().unwrap().is_empty(), "no frame was refused");
    assert_eq!(delivered as u64, sent);
    assert!(
        remaps[..remaps.len() - 1]
            .iter()
            .all(|(edge, _)| edge.is_closed())
    );
    assert!(current > 0);
}

/// Counts what reaches it, and what reaches it after it was told the edge above completed.
#[derive(Default)]
struct Counting {
    pushed: AtomicUsize,
    completions: AtomicUsize,
    late: AtomicUsize,
}

impl LatticeTerminal for Counting {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Counting {
    fn push(&self, _frame: FrameBox) {
        if self.completions.load(Ordering::SeqCst) > 0 {
            self.late.fetch_add(1, Ordering::SeqCst);
        }
        self.pushed.fetch_add(1, Ordering::SeqCst);
    }

    fn on_complete(&self) {
        self.completions.fetch_add(1, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {}
}

fn counting_edge(registry: &Arc<UpstreamRegistry>) -> (Arc<LatticeEdge>, Arc<Counting>) {
    let edge = LatticeEdge::new(registry, Arc::new(AtomicBool::new(false)));
    let receiver = Arc::new(Counting::default());
    edge.add_downstream(receiver.clone());
    (edge, receiver)
}

#[cfg(not(miri))]
const REMAPS: usize = 1_000;
#[cfg(miri)]
const REMAPS: usize = 12;
/// How many times the remap race runs in one test.
#[cfg(not(miri))]
const RACES: usize = 20;
#[cfg(miri)]
const RACES: usize = 1;
#[cfg(not(miri))]
const PUSHERS: u64 = 8;
#[cfg(miri)]
const PUSHERS: u64 = 3;

/// What `pushers` threads pushing through a two-way vertex saw while it was remapped `remaps` times, each time to
/// two fresh downstreams.
struct RemapRace {
    sent: u64,
    receivers: Vec<Arc<Counting>>,
    edges: Vec<Arc<LatticeEdge>>,
    fates: Fates,
}

fn race_remaps(pushers: u64, remaps: usize) -> RemapRace {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "validated", 2);
    let fates = Fates::default();
    let stop = Arc::new(AtomicBool::new(false));
    let started = Arc::new(AtomicUsize::new(0));
    let mut receivers = Vec::new();
    let mut edges = Vec::new();
    let mut remap = |vertex: &LatticeVertex| {
        let pair: Vec<_> = (0..2).map(|_| counting_edge(&registry)).collect();
        let handles: Vec<_> = pair.iter().map(|(edge, _)| node(edge)).collect();
        assert!(map(vertex, &[0, 1], &handles));
        for (edge, receiver) in pair {
            edges.push(edge);
            receivers.push(receiver);
        }
    };
    remap(&vertex);

    let producers: Vec<_> = (0..pushers)
        .map(|producer| {
            let (vertex, fates, stop) = (vertex.clone(), fates.clone(), stop.clone());
            let started = started.clone();
            thread::spawn(move || {
                vertex.edge().registry().register_reader();
                let mut sent = 0_u64;
                while !stop.load(Ordering::Acquire) {
                    if sent == 1 {
                        started.fetch_add(1, Ordering::SeqCst);
                    }
                    let id = producer * 1_000_000 + sent;
                    let mut frame = Tracked::new(id, &fates);
                    frame
                        .header_mut()
                        .set_routing_hash(id.wrapping_mul(0x9E37_79B9_7F4A_7C15));
                    vertex.push(frame);
                    sent += 1;
                }
                sent
            })
        })
        .collect();
    // Remap only once every pusher is pushing, and keep pushing until the last remap is done.
    while started.load(Ordering::SeqCst) < pushers as usize {
        thread::yield_now();
    }
    for _ in 0..remaps {
        remap(&vertex);
    }
    stop.store(true, Ordering::Release);
    let sent = producers
        .into_iter()
        .map(|producer| producer.join().unwrap())
        .sum();
    RemapRace {
        sent,
        receivers,
        edges,
        fates,
    }
}

#[test]
fn pushes_racing_remaps_reach_only_validated_downstreams() {
    for _ in 0..RACES {
        check_pushes_racing_remaps_reach_only_validated_downstreams();
    }
}

/// One race of `pushes_racing_remaps_reach_only_validated_downstreams`.
fn check_pushes_racing_remaps_reach_only_validated_downstreams() {
    let race = race_remaps(PUSHERS, REMAPS);
    assert!(race.sent >= PUSHERS, "every pusher pushed");
    assert!(
        race.fates.lock().unwrap().is_empty(),
        "no frame was refused: {:?}",
        race.fates
            .lock()
            .unwrap()
            .iter()
            .take(3)
            .collect::<Vec<_>>()
    );
    let delivered: usize = race
        .receivers
        .iter()
        .map(|receiver| receiver.pushed.load(Ordering::SeqCst))
        .sum();
    assert_eq!(delivered as u64, race.sent, "no frame is lost or doubled");
    let late: usize = race
        .receivers
        .iter()
        .map(|receiver| receiver.late.load(Ordering::SeqCst))
        .sum();
    assert_eq!(late, 0, "a frame reached a downstream a remap had closed");
}

#[test]
fn the_last_reader_of_a_retired_generation_closes_its_dropped_downstreams_once() {
    for _ in 0..RACES {
        check_the_last_reader_closes_its_dropped_downstreams();
    }
}

/// One race of `the_last_reader_of_a_retired_generation_closes_its_dropped_downstreams_once`.
fn check_the_last_reader_closes_its_dropped_downstreams() {
    let race = race_remaps(PUSHERS, REMAPS);
    let (last, dropped) = race.receivers.split_at(race.receivers.len() - 2);
    for receiver in last {
        assert_eq!(
            receiver.completions.load(Ordering::SeqCst),
            1,
            "a dropped downstream is closed exactly once"
        );
    }
    for receiver in dropped {
        assert_eq!(receiver.completions.load(Ordering::SeqCst), 0);
    }
    assert!(
        race.edges[..race.edges.len() - 2]
            .iter()
            .all(|edge| edge.is_closed())
    );
    assert!(
        race.edges[race.edges.len() - 2..]
            .iter()
            .all(|edge| !edge.is_closed())
    );
}

#[test]
fn a_panicking_routing_function_gives_its_count_back() {
    let registry = registry();
    let vertex = LatticeVertex::with_routing(&registry, "route-panic", 1, |_, _| {
        panic!("the routing function broke")
    });
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));

    let pushed = panic::catch_unwind(AssertUnwindSafe(|| vertex.try_push(frame(1))));
    assert!(pushed.is_err());
    assert!(receiver.received().is_empty());

    // A leaked count would keep the retired generation from releasing its downstream.
    assert!(map(&vertex, &[], &[]));
    assert!(
        edge.is_closed(),
        "the generation's last reader gave its count back"
    );
}

#[test]
fn releasing_the_last_reader_inside_a_hot_scope_takes_the_book_off_it() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "hot-release", 1);
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    let held = vertex.hold_routing();
    assert!(map(&vertex, &[], &[]));
    assert!(!edge.is_closed());

    // The thread that drops the last count may be a worker mid-push; the book is lifecycle state, and a debug build
    // aborts when it is taken inside a hot scope.
    let _hot = HotScope::enter();
    drop(held);

    assert!(edge.is_closed());
    assert!(receiver.is_completed());
}

#[test]
fn closing_publishes_no_active_downstreams() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "closed-map", 2);
    let (edge, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[1], &[None, node(&edge)]));

    vertex.close();

    assert_eq!(vertex.active_downstream_index(0), None);
    assert_eq!(vertex.active_downstream_index(1), None);
}

fn counter() -> (Arc<AtomicUsize>, impl FnOnce() + Send + 'static) {
    let count = Arc::new(AtomicUsize::new(0));
    let increment = count.clone();
    (count, move || {
        increment.fetch_add(1, Ordering::AcqRel);
    })
}

#[test]
fn retirement_waits_until_no_generation_routes_to_the_child() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "retire", 2);
    let (child, _) = receiving_edge(&registry);
    let (other, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    let held = vertex.hold_routing();

    let (retired, action) = counter();
    child.defer_retirement(Box::new(action));
    assert_eq!(retired.load(Ordering::Acquire), 0);

    assert!(map(&vertex, &[1], &[None, node(&other)]));
    assert_eq!(
        retired.load(Ordering::Acquire),
        0,
        "a held generation still routes to it"
    );
    assert!(!child.is_closed());

    drop(held);
    assert_eq!(retired.load(Ordering::Acquire), 1);
    assert!(child.is_closed());

    let (late, action) = counter();
    child.defer_retirement(Box::new(action));
    assert_eq!(
        late.load(Ordering::Acquire),
        1,
        "an unrouted child retires at once"
    );
}

const HANG: Duration = Duration::from_secs(10);

struct GatedRetirement {
    action: Box<dyn FnOnce() + Send>,
    release: mpsc::Sender<()>,
    done: mpsc::Receiver<Option<String>>,
}

/// A retirement action that records its thread name, blocks until the test opens its release gate,
/// and then reports the recorded name. Any caller that runs the retirement inline before the gate
/// opens blocks until `HANG` and fails the test.
fn gated_retirement() -> GatedRetirement {
    let (release, release_rx) = mpsc::channel();
    let (done_tx, done) = mpsc::channel();
    let action = Box::new(move || {
        let ran_on = thread::current().name().map(str::to_owned);
        release_rx
            .recv_timeout(HANG)
            .expect("retirement waited for release gate: it ran inline on the caller thread");
        let _ = done_tx.send(ran_on);
    });
    GatedRetirement {
        action,
        release,
        done,
    }
}

/// A retirement can close a clone and wait for its workers, and the last holder of a retired generation may be one of
/// those workers (or any worker): it must not wait there. The retirement goes to a thread of its own, and the worker's
/// `refresh_view` returns at once.
#[test]
fn a_retirement_never_runs_on_the_worker_that_let_go_of_the_generation_last() {
    let registry = registry();
    let vertex = Arc::new(LatticeVertex::new(&registry, "retire-worker", 2));
    let (child, _) = receiving_edge(&registry);
    let (other, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    let GatedRetirement {
        action,
        release,
        done,
    } = gated_retirement();
    child.defer_retirement(action);
    let (ready_tx, ready_rx) = mpsc::channel();
    let (go_tx, go_rx) = mpsc::channel::<()>();
    let worker = {
        let (registry, vertex) = (registry.clone(), vertex.clone());
        thread::Builder::new()
            .name("worker-b".into())
            .spawn(move || {
                registry.register();
                // The worker's view holds the first generation.
                assert_eq!(vertex.with_routing_state(|state| state.len()), 1);
                ready_tx.send(()).unwrap();
                go_rx
                    .recv_timeout(HANG)
                    .expect("test never signaled worker");
                registry.refresh_view();
            })
            .unwrap()
    };
    ready_rx
        .recv_timeout(HANG)
        .expect("worker never registered");
    // The new generation no longer routes to the child; the worker's view is the first generation's last holder.
    assert!(map(&vertex, &[1], &[None, node(&other)]));
    assert_eq!(done.try_recv(), Err(mpsc::TryRecvError::Empty));
    go_tx.send(()).unwrap();
    worker.join().unwrap();
    assert_eq!(
        done.try_recv(),
        Err(mpsc::TryRecvError::Empty),
        "retirement must still be waiting on the release gate (Disconnected means it ran inline and timed out)"
    );
    release
        .send(())
        .expect("retirement gate closed early: it ran inline on the worker");
    let ran_on = done.recv_timeout(HANG).expect("the retirement never ran");
    assert_eq!(ran_on.as_deref(), Some("retire-worker-retire"));
    assert!(child.is_closed());
}

/// A light reader (a producer thread, another lattice's worker) can be the last holder too: the generation it upgraded
/// for a read outlives the writer's own hold, and its release at the end of the read must not run the retirement there.
#[test]
fn a_retirement_never_runs_on_a_light_reader_that_let_go_of_the_generation_last() {
    let registry = registry();
    let vertex = Arc::new(LatticeVertex::new(&registry, "retire-light", 2));
    let (child, _) = receiving_edge(&registry);
    let (other, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    let GatedRetirement {
        action,
        release,
        done,
    } = gated_retirement();
    child.defer_retirement(action);
    let (reading_tx, reading_rx) = mpsc::channel();
    let (go_tx, go_rx) = mpsc::channel::<()>();
    let reader = {
        let vertex = vertex.clone();
        thread::Builder::new()
            .name("producer".into())
            .spawn(move || {
                // Not a worker: a light reader. It holds the first generation for the length of this read.
                vertex.with_routing_state(|state| {
                    assert_eq!(state.len(), 1);
                    reading_tx.send(()).unwrap();
                    go_rx
                        .recv_timeout(HANG)
                        .expect("test never signaled reader");
                });
            })
            .unwrap()
    };
    reading_rx
        .recv_timeout(HANG)
        .expect("reader never entered routing state");
    // The remap replaces the generation; the reader's upgrade is now the last hold on it.
    assert!(map(&vertex, &[1], &[None, node(&other)]));
    assert_eq!(done.try_recv(), Err(mpsc::TryRecvError::Empty));
    go_tx.send(()).unwrap();
    reader.join().unwrap();
    assert_eq!(
        done.try_recv(),
        Err(mpsc::TryRecvError::Empty),
        "retirement must still be waiting on the release gate (Disconnected means it ran inline and timed out)"
    );
    release
        .send(())
        .expect("retirement gate closed early: it ran inline on the reader");
    let ran_on = done.recv_timeout(HANG).expect("the retirement never ran");
    assert_eq!(ran_on.as_deref(), Some("retire-light-retire"));
}

/// The vertex's own drop can be the last hold on its generation, on a frame-path thread that held the last upgraded
/// `Weak`. The retirements still waiting for a generation to be released would never run (the release needs the vertex,
/// which is gone), so the drop hands them to a thread of their own, and waits for nothing.
#[test]
fn dropping_a_vertex_hands_its_pending_retirements_to_a_thread_and_waits_for_nothing() {
    let registry = registry();
    let vertex = Arc::new(LatticeVertex::new(&registry, "retire-drop", 1));
    let (child, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    // A route holds the generation, so the retirements wait for it.
    let held = vertex.hold_routing();
    let GatedRetirement {
        action,
        release,
        done,
    } = gated_retirement();
    child.defer_retirement(action);
    let (closed_tx, closed_rx) = mpsc::channel();
    vertex.close_after_routes_retire(move || {
        let _ = closed_tx.send(thread::current().name().map(str::to_owned));
    });
    let worker = thread::Builder::new()
        .name("worker-d".into())
        .spawn({
            let registry = registry.clone();
            move || {
                registry.register();
                drop(vertex);
            }
        })
        .unwrap();
    worker.join().unwrap();
    drop(held);
    assert_eq!(
        done.try_recv(),
        Err(mpsc::TryRecvError::Empty),
        "retirement must still be waiting on the release gate (Disconnected means it ran inline and timed out)"
    );
    release
        .send(())
        .expect("retirement gate closed early: it ran inline on the dropping thread");
    let ran_on = done.recv_timeout(HANG).expect("the retirement never ran");
    let closed_on = closed_rx
        .recv_timeout(HANG)
        .expect("the close retirement never ran");
    assert_eq!(ran_on.as_deref(), Some("retire-drop-retire"));
    assert_eq!(closed_on.as_deref(), Some("retire-drop-retire"));
}

#[test]
fn a_retirement_never_runs_in_the_exit_of_a_thread_whose_mailbox_held_the_last_generation() {
    let registry = registry();
    let vertex = Arc::new(LatticeVertex::new(&registry, "retire-exit", 2));
    let (child, _) = receiving_edge(&registry);
    let (other, _) = receiving_edge(&registry);
    // The first generation routes to `other` only.
    assert!(map(&vertex, &[1], &[None, node(&other)]));
    let (ready_tx, ready_rx) = mpsc::channel();
    let (go_tx, go_rx) = mpsc::channel::<()>();
    let reader = thread::Builder::new()
        .name("exiting".into())
        .spawn({
            let (registry, vertex) = (registry.clone(), vertex.clone());
            move || {
                registry.register_reader();
                assert_eq!(vertex.with_routing_state(|state| state.len()), 1);
                ready_tx.send(()).unwrap();
                go_rx
                    .recv_timeout(HANG)
                    .expect("test never signaled reader");
                // Exits without draining: the later generations are updates in its mailbox.
            }
        })
        .unwrap();
    ready_rx
        .recv_timeout(HANG)
        .expect("reader never registered");
    // Generation two routes to the child; generation three does not. Once the store lets go of two, the reader's
    // mailbox holds the last reference to it.
    assert!(map(&vertex, &[0], &[node(&child)]));
    let GatedRetirement {
        action,
        release,
        done,
    } = gated_retirement();
    child.defer_retirement(action);
    assert!(map(&vertex, &[1], &[None, node(&other)]));
    assert_eq!(done.try_recv(), Err(mpsc::TryRecvError::Empty));
    go_tx.send(()).unwrap();
    reader.join().unwrap();
    assert_eq!(
        done.try_recv(),
        Err(mpsc::TryRecvError::Empty),
        "retirement must still be waiting on the release gate (Disconnected means it ran inline and timed out)"
    );
    release
        .send(())
        .expect("retirement gate closed early: it ran in the thread's exit");
    let ran_on = done.recv_timeout(HANG).expect("the retirement never ran");
    assert_eq!(ran_on.as_deref(), Some("retire-exit-retire"));
}

#[test]
fn a_panicking_retirement_does_not_stop_the_rest() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "retire-panic", 1);
    let (child, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    child.defer_retirement(Box::new(|| panic!("retirement failed")));
    let (retired, action) = counter();
    child.defer_retirement(Box::new(action));

    assert!(map(&vertex, &[], &[]));

    assert_eq!(retired.load(Ordering::Acquire), 1);
    assert!(child.is_closed());
}

#[test]
fn close_retirements_wait_for_held_generations() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "close-retire", 1);
    let (child, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));
    let held = vertex.hold_routing();

    let (first, action) = counter();
    vertex.close_after_routes_retire(action);
    let (second, action) = counter();
    vertex.close_after_routes_retire(action);
    assert!(vertex.is_closed());
    assert_eq!(
        first.load(Ordering::Acquire) + second.load(Ordering::Acquire),
        0
    );
    assert!(!child.is_closed());

    drop(held);
    assert!(child.is_closed());
    assert_eq!(first.load(Ordering::Acquire), 1);
    assert_eq!(second.load(Ordering::Acquire), 1);

    let (late, action) = counter();
    vertex.close_after_routes_retire(action);
    assert_eq!(late.load(Ordering::Acquire), 1, "routing is already closed");
}

struct ReenteringCompletion {
    vertex: Weak<LatticeVertex>,
    downstream_closing: Arc<AtomicBool>,
    late_retirement_observed_close: Arc<AtomicBool>,
}

impl LatticeTerminal for ReenteringCompletion {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for ReenteringCompletion {
    fn push(&self, _frame: FrameBox) {}

    fn on_complete(&self) {
        let vertex = self.vertex.upgrade().expect("vertex is closing");
        let closing = self.downstream_closing.clone();
        let observed = self.late_retirement_observed_close.clone();
        self.downstream_closing.store(true, Ordering::Release);
        vertex.close_after_routes_retire(move || {
            observed.store(!closing.load(Ordering::Acquire), Ordering::Release);
        });
        self.downstream_closing.store(false, Ordering::Release);
    }

    fn on_error(&self, _error: Failure) {}
}

#[test]
fn a_reentrant_close_retirement_waits_for_downstream_completion() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "reentrant-close", 1);
    let child = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    let observed = Arc::new(AtomicBool::new(false));
    child.add_downstream(Arc::new(ReenteringCompletion {
        vertex: Arc::downgrade(&vertex),
        downstream_closing: Arc::new(AtomicBool::new(false)),
        late_retirement_observed_close: observed.clone(),
    }));
    assert!(map(&vertex, &[0], &[node(&child)]));

    vertex.close_after_routes_retire(|| {});
    assert!(observed.load(Ordering::Acquire));
}

#[test]
fn closing_an_unmapped_vertex_retires_at_once() {
    let vertex = LatticeVertex::new(&registry(), "close-empty", 1);
    let (closed, action) = counter();
    vertex.close_after_routes_retire(action);
    assert_eq!(closed.load(Ordering::Acquire), 1);
}

#[test]
fn a_dropped_vertex_leaves_its_downstreams_alone() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "dropped", 1);
    let (child, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&child)]));

    drop(vertex);

    assert!(!child.is_closed());
    assert!(!receiver.is_completed());
    assert!(child.parent().is_none());
}

#[test]
fn close_retirements_wait_for_every_generation() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "close-generations", 1);
    let (first, _) = receiving_edge(&registry);
    let (second, _) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&first)]));
    let older = vertex.hold_routing();
    assert!(map(&vertex, &[0], &[node(&second)]));
    let newer = vertex.hold_routing();

    let (closed, action) = counter();
    vertex.close_after_routes_retire(action);
    drop(newer);
    assert!(second.is_closed());
    assert_eq!(
        closed.load(Ordering::Acquire),
        0,
        "the older generation still routes"
    );
    assert!(!first.is_closed());

    drop(older);
    assert!(first.is_closed());
    assert_eq!(closed.load(Ordering::Acquire), 1);
}

#[test]
fn a_push_during_a_request_counts_as_work_for_the_worker() {
    /// Pushes one queued frame per unit of demand, on the requesting thread.
    #[derive(Default)]
    struct Synchronous {
        downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
        frames: Mutex<Vec<FrameBox>>,
    }

    impl LatticeSource for Synchronous {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            *self.downstream.lock().unwrap() = Some(downstream);
        }
        fn pull(
            &self,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> u64 {
            0
        }
        fn request(&self, demand: u64) {
            let downstream = self.downstream.lock().unwrap().clone().unwrap();
            for _ in 0..demand {
                let Some(frame) = self.frames.lock().unwrap().pop() else {
                    return;
                };
                downstream.push(frame);
            }
        }
        fn complete(&self) {}
        fn is_complete(&self) -> bool {
            false
        }
    }

    let registry = registry();
    registry.register();
    let vertex = LatticeVertex::new(&registry, "evidence", 1);
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    let source = Arc::new(Synchronous::default());
    vertex.ingest(source.clone()).unwrap();
    let productive = || registry.with_thread_queue(|queue| queue.productive_handle_count());

    assert_eq!(vertex.edge().pull(&mut |_| {}, &mut |_| false, 1), 0);
    assert_eq!(productive(), Some(0));

    source.frames.lock().unwrap().push(frame(8));
    vertex.edge().request(1);

    assert_eq!(receiver.received(), [8]);
    assert_eq!(productive(), Some(1));
}

#[test]
fn attaching_to_a_vertex_that_closed_meanwhile_completes_the_source() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "closed-meanwhile", 1);
    let interceptor = UpstreamInterceptor::new(&vertex);
    vertex.close();
    let source = Arc::new(DeferredSource::default());

    interceptor.add_upstream(source.clone());

    assert!(interceptor.is_complete());
    assert!(source.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn attaching_after_the_vertex_is_gone_completes_the_source() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "gone", 1);
    let interceptor = UpstreamInterceptor::new(&vertex);
    drop(vertex);
    let source = Arc::new(DeferredSource::default());

    interceptor.add_upstream(source.clone());

    assert!(interceptor.is_complete());
    assert!(source.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
    let counts = Arc::new(LifecycleCounts::default());
    interceptor.push(LifecycleFrame::new(1, &counts));
    interceptor.push(LifecycleFrame::killed(2, &counts));
    counts.assert_plainly_dropped(2);
}

/// A source that records what it is doing, so a test can see actions interleave with it.
#[derive(Default)]
struct Watched {
    /// Inside a `pull` or `request`.
    busy: AtomicBool,
    /// Inside a serialized action.
    acting: AtomicBool,
    overlaps: AtomicUsize,
    complete: AtomicBool,
    drops: Mutex<Option<Arc<AtomicUsize>>>,
}

impl Watched {
    fn work(&self) {
        if self.acting.load(Ordering::SeqCst) {
            self.overlaps.fetch_add(1, Ordering::SeqCst);
        }
        self.busy.store(true, Ordering::SeqCst);
        std::hint::spin_loop();
        self.busy.store(false, Ordering::SeqCst);
    }
}

impl Drop for Watched {
    fn drop(&mut self) {
        if let Some(drops) = self.drops.lock().unwrap().as_ref() {
            drops.fetch_add(1, Ordering::SeqCst);
        }
    }
}

impl LatticeSource for Watched {
    fn add_downstream(self: Arc<Self>, _downstream: Arc<dyn LatticeReceiver>) {}

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        self.work();
        0
    }

    fn request(&self, _demand: u64) {
        self.work();
    }

    fn complete(&self) {
        self.complete.store(true, Ordering::Release);
    }

    fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

fn ingest_watched(name: &str) -> (Arc<LatticeVertex>, Arc<Watched>, Arc<UpstreamInterceptor>) {
    let vertex = LatticeVertex::new(&registry(), name, 1);
    let source = Arc::new(Watched::default());
    let interceptor = vertex.ingest(source.clone()).unwrap();
    (vertex, source, interceptor)
}

/// Whether the claim is free: takes it and gives it back.
fn given_back(interceptor: &UpstreamInterceptor) -> bool {
    interceptor
        .try_acquire()
        .map(|claim| interceptor.release(claim))
        .is_some()
}

/// An action that adds one to `counter`.
fn bump(counter: &Arc<AtomicUsize>) -> Box<dyn FnOnce() + Send> {
    let counter = counter.clone();
    Box::new(move || {
        counter.fetch_add(1, Ordering::SeqCst);
    })
}

#[test]
fn serialize_runs_at_once_when_no_worker_holds_the_source() {
    let (_vertex, _source, interceptor) = ingest_watched("serialize-now");
    let ran = Arc::new(AtomicUsize::new(0));

    interceptor.serialize(bump(&ran));

    assert_eq!(ran.load(Ordering::SeqCst), 1);
    assert!(given_back(&interceptor), "the claim was given back");
}

#[test]
fn serialize_runs_at_release_when_another_worker_holds_the_source() {
    let (_vertex, _source, interceptor) = ingest_watched("serialize-later");
    let (acquired_tx, acquired_rx) = mpsc::channel();
    let (go_tx, go_rx) = mpsc::channel::<()>();
    let worker = {
        let interceptor = interceptor.clone();
        thread::spawn(move || {
            let claim = interceptor.try_acquire().unwrap();
            acquired_tx.send(()).unwrap();
            go_rx.recv().unwrap();
            interceptor.release(claim);
            thread::current().id()
        })
    };
    acquired_rx.recv().unwrap();

    let ran_on = Arc::new(Mutex::new(None));
    let recorded = ran_on.clone();
    interceptor.serialize(Box::new(move || {
        *recorded.lock().unwrap() = Some(thread::current().id());
    }));
    assert!(
        ran_on.lock().unwrap().is_none(),
        "the action waits for the holder"
    );

    go_tx.send(()).unwrap();
    let worker_id = worker.join().unwrap();
    assert_eq!(*ran_on.lock().unwrap(), Some(worker_id));
}

/// A source whose `pull` serializes an action through its receiver.
struct SerializingSource {
    downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
    in_pull: Arc<AtomicBool>,
    ran_during_pull: Arc<AtomicBool>,
    ran: Arc<AtomicBool>,
}

impl LatticeSource for SerializingSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        *self.downstream.lock().unwrap() = Some(downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        self.in_pull.store(true, Ordering::SeqCst);
        let downstream = self.downstream.lock().unwrap().clone().unwrap();
        let (in_pull, during, ran) = (
            self.in_pull.clone(),
            self.ran_during_pull.clone(),
            self.ran.clone(),
        );
        downstream.serialize(Box::new(move || {
            during.store(in_pull.load(Ordering::SeqCst), Ordering::SeqCst);
            ran.store(true, Ordering::SeqCst);
        }));
        self.in_pull.store(false, Ordering::SeqCst);
        0
    }

    fn request(&self, _demand: u64) {}

    fn complete(&self) {}

    fn is_complete(&self) -> bool {
        false
    }
}

#[test]
fn serialize_from_inside_the_sources_own_pull_runs_before_release() {
    let vertex = LatticeVertex::new(&registry(), "serialize-own-pull", 1);
    let (in_pull, during, ran) = (
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
        Arc::new(AtomicBool::new(false)),
    );
    let source = Arc::new(SerializingSource {
        downstream: Mutex::new(None),
        in_pull,
        ran_during_pull: during.clone(),
        ran: ran.clone(),
    });
    let interceptor = vertex.ingest(source).unwrap();
    let mut claim = interceptor.try_acquire().unwrap();

    assert_eq!(
        interceptor.pull(&mut claim, &mut |_| {}, &mut |_| false, 1),
        Some(0)
    );
    assert!(
        !ran.load(Ordering::SeqCst),
        "the action waits for the pull to end"
    );

    interceptor.release(claim);
    assert!(ran.load(Ordering::SeqCst));
    assert!(!during.load(Ordering::SeqCst), "and never overlapped it");
}

#[test]
fn an_action_never_runs_while_a_pull_or_request_is_in_progress() {
    const ACTIONS: usize = 10_000;
    let (_vertex, source, interceptor) = ingest_watched("never-overlaps");
    let ran = Arc::new(AtomicUsize::new(0));
    let workers: Vec<_> = (0..4)
        .map(|_| {
            let interceptor = interceptor.clone();
            thread::spawn(move || {
                for _ in 0..ACTIONS {
                    if let Some(mut claim) = interceptor.try_acquire() {
                        interceptor.request(&mut claim, 1);
                        interceptor.pull(&mut claim, &mut |_| {}, &mut |_| false, 1);
                        interceptor.release(claim);
                    }
                }
            })
        })
        .collect();
    let serializer = {
        let (interceptor, source, ran) = (interceptor.clone(), source.clone(), ran.clone());
        thread::spawn(move || {
            for _ in 0..ACTIONS {
                let (source, ran) = (source.clone(), ran.clone());
                interceptor.serialize(Box::new(move || {
                    source.acting.store(true, Ordering::SeqCst);
                    if source.busy.load(Ordering::SeqCst) {
                        source.overlaps.fetch_add(1, Ordering::SeqCst);
                    }
                    std::hint::spin_loop();
                    source.acting.store(false, Ordering::SeqCst);
                    ran.fetch_add(1, Ordering::SeqCst);
                }));
            }
        })
    };
    for worker in workers {
        worker.join().unwrap();
    }
    serializer.join().unwrap();

    assert_eq!(source.overlaps.load(Ordering::SeqCst), 0);
    assert_eq!(ran.load(Ordering::SeqCst), ACTIONS);
}

#[test]
fn release_races_serialize_and_no_action_is_stranded() {
    const ACTIONS: usize = 10_000;
    let (_vertex, _source, interceptor) = ingest_watched("no-strand");
    let ran = Arc::new(AtomicUsize::new(0));
    let workers: Vec<_> = (0..4)
        .map(|_| {
            let interceptor = interceptor.clone();
            thread::spawn(move || {
                for _ in 0..ACTIONS * 2 {
                    if let Some(claim) = interceptor.try_acquire() {
                        interceptor.release(claim);
                    }
                }
            })
        })
        .collect();
    let serializers: Vec<_> = (0..2)
        .map(|_| {
            let (interceptor, ran) = (interceptor.clone(), ran.clone());
            thread::spawn(move || {
                for _ in 0..ACTIONS / 2 {
                    interceptor.serialize(bump(&ran));
                }
            })
        })
        .collect();
    for thread in workers.into_iter().chain(serializers) {
        thread.join().unwrap();
    }

    assert_eq!(ran.load(Ordering::SeqCst), ACTIONS);
}

#[test]
fn actions_run_in_the_order_they_were_handed_over() {
    let (_vertex, _source, interceptor) = ingest_watched("order-of-actions");
    let claim = interceptor.try_acquire().unwrap();
    let seen = Arc::new(Mutex::new(Vec::new()));
    for id in 0..5 {
        let seen = seen.clone();
        interceptor.serialize(Box::new(move || seen.lock().unwrap().push(id)));
    }
    assert!(seen.lock().unwrap().is_empty());

    interceptor.release(claim);

    assert_eq!(*seen.lock().unwrap(), [0, 1, 2, 3, 4]);
}

#[test]
fn an_action_that_serializes_another_runs_it_in_the_same_drain() {
    let (_vertex, _source, interceptor) = ingest_watched("nested-serialize");
    let ran = Arc::new(AtomicUsize::new(0));
    let (inner, counter) = (interceptor.clone(), ran.clone());
    interceptor.serialize(Box::new(move || {
        inner.serialize(bump(&counter));
        assert_eq!(
            counter.load(Ordering::SeqCst),
            0,
            "queued behind this action"
        );
    }));
    assert_eq!(ran.load(Ordering::SeqCst), 1);
    assert!(given_back(&interceptor), "the claim was given back");
}

#[test]
fn a_panicking_action_does_not_stop_the_rest() {
    let (_vertex, _source, interceptor) = ingest_watched("panicking-action");
    let ran = Arc::new(AtomicUsize::new(0));
    let claim = interceptor.try_acquire().unwrap();
    interceptor.serialize(Box::new(|| panic!("an action broke")));
    interceptor.serialize(bump(&ran));

    interceptor.release(claim);

    assert_eq!(ran.load(Ordering::SeqCst), 1);
    assert!(given_back(&interceptor));
}

#[test]
fn the_interceptor_drops_its_source_when_it_finishes() {
    let vertex = LatticeVertex::new(&registry(), "drops-source", 1);
    let drops = Arc::new(AtomicUsize::new(0));
    let source = Arc::new(Watched::default());
    *source.drops.lock().unwrap() = Some(drops.clone());
    let interceptor = vertex.ingest(source).unwrap();
    let claim = interceptor.try_acquire().unwrap();

    interceptor.on_complete();
    assert_eq!(
        drops.load(Ordering::SeqCst),
        0,
        "a worker still holds the source"
    );

    interceptor.release(claim);
    assert_eq!(drops.load(Ordering::SeqCst), 1);
}

#[test]
fn an_interceptor_does_not_keep_a_source_that_holds_it() {
    let vertex = LatticeVertex::new(&registry(), "no-cycle", 1);
    let source = Arc::new(Watched::default());
    let weak = Arc::downgrade(&source);
    let interceptor = vertex.ingest(source).unwrap();
    assert!(weak.upgrade().is_some());

    interceptor.on_error("broken".into());

    assert!(
        weak.upgrade().is_none(),
        "the source held the interceptor, and the interceptor let the source go"
    );
}

#[test]
fn a_source_that_arrives_after_the_interceptor_finished_is_completed_and_not_kept() {
    let vertex = LatticeVertex::new(&registry(), "late-source", 1);
    let interceptor = UpstreamInterceptor::new(&vertex);
    interceptor.on_complete();
    let source = Arc::new(Watched::default());
    let weak = Arc::downgrade(&source);

    interceptor.add_upstream(source.clone());
    assert!(source.is_complete());
    drop(source);

    assert!(weak.upgrade().is_none());
}

#[test]
fn complete_completes_the_source_through_serialize() {
    let (_vertex, source, interceptor) = ingest_watched("complete-serialized");
    let claim = interceptor.try_acquire().unwrap();

    interceptor.complete();
    assert!(interceptor.is_complete());
    assert!(!source.is_complete(), "the holder is inside the source");

    interceptor.release(claim);
    assert!(source.is_complete());
}

#[test]
fn a_release_and_a_serialize_in_the_same_instant_never_strand_the_action() {
    const ROUNDS: usize = 20_000;
    let (_vertex, _source, interceptor) = ingest_watched("same-instant");
    let ran = Arc::new(AtomicUsize::new(0));
    let start = Arc::new(AtomicUsize::new(0));
    let finished = Arc::new(AtomicUsize::new(0));
    let spin_until = |flag: &AtomicUsize, value: usize| {
        while flag.load(Ordering::Acquire) < value {
            std::hint::spin_loop();
        }
    };
    let worker = {
        let (interceptor, start, finished) = (interceptor.clone(), start.clone(), finished.clone());
        thread::spawn(move || {
            for round in 1..=ROUNDS {
                spin_until(&start, round);
                if let Some(claim) = interceptor.try_acquire() {
                    interceptor.release(claim);
                }
                finished.fetch_add(1, Ordering::AcqRel);
            }
        })
    };
    let serializer = {
        let (interceptor, ran, start, finished) = (
            interceptor.clone(),
            ran.clone(),
            start.clone(),
            finished.clone(),
        );
        thread::spawn(move || {
            for round in 1..=ROUNDS {
                spin_until(&start, round);
                interceptor.serialize(bump(&ran));
                finished.fetch_add(1, Ordering::AcqRel);
            }
        })
    };
    for round in 1..=ROUNDS {
        start.store(round, Ordering::Release);
        spin_until(&finished, round * 2);
        assert_eq!(
            ran.load(Ordering::SeqCst),
            round,
            "round {round} stranded its action"
        );
    }
    worker.join().unwrap();
    serializer.join().unwrap();
}

#[test]
fn two_serializers_and_a_release_in_the_same_instant_never_strand_an_action() {
    const ROUNDS: usize = 20_000;
    let (_vertex, _source, interceptor) = ingest_watched("two-serializers");
    let ran = Arc::new(AtomicUsize::new(0));
    let start = Arc::new(AtomicUsize::new(0));
    let finished = Arc::new(AtomicUsize::new(0));
    let spin_until = |flag: &AtomicUsize, value: usize| {
        while flag.load(Ordering::Acquire) < value {
            std::hint::spin_loop();
        }
    };
    let worker = {
        let (interceptor, start, finished) = (interceptor.clone(), start.clone(), finished.clone());
        thread::spawn(move || {
            for round in 1..=ROUNDS {
                spin_until(&start, round);
                if let Some(claim) = interceptor.try_acquire() {
                    interceptor.release(claim);
                }
                finished.fetch_add(1, Ordering::AcqRel);
            }
        })
    };
    let serializers: Vec<_> = (0..2)
        .map(|_| {
            let (interceptor, ran, start, finished) = (
                interceptor.clone(),
                ran.clone(),
                start.clone(),
                finished.clone(),
            );
            thread::spawn(move || {
                for round in 1..=ROUNDS {
                    spin_until(&start, round);
                    interceptor.serialize(bump(&ran));
                    finished.fetch_add(1, Ordering::AcqRel);
                }
            })
        })
        .collect();
    for round in 1..=ROUNDS {
        start.store(round, Ordering::Release);
        spin_until(&finished, round * 3);
        assert_eq!(
            ran.load(Ordering::SeqCst),
            round * 2,
            "round {round} stranded an action"
        );
    }
    worker.join().unwrap();
    for serializer in serializers {
        serializer.join().unwrap();
    }
}

#[test]
fn the_source_is_in_place_before_a_worker_can_find_the_handle() {
    for round in 0..300 {
        let registry = registry();
        let vertex = LatticeVertex::new(&registry, "installed-first", 1);
        let interceptor = UpstreamInterceptor::new(&vertex);
        let source = Arc::new(DeferredSource::default());
        let observer = {
            let (registry, interceptor, source) =
                (registry.clone(), interceptor.clone(), source.clone());
            thread::spawn(move || {
                while registry.upstream_handle_count() == 0 {
                    std::hint::spin_loop();
                }
                let mut claim = interceptor.try_acquire().expect("nothing else holds it");
                interceptor.request(&mut claim, 1);
                interceptor.release(claim);
                assert_eq!(
                    source.requested.load(Ordering::Relaxed),
                    1,
                    "round {round}: a request that found the handle reached the source"
                );
            })
        };
        interceptor.add_upstream(source);
        observer.join().unwrap();
    }
}

#[test]
fn a_new_source_is_never_taken_for_a_dropped_one_at_the_same_address() {
    let vertex = LatticeVertex::new(&registry(), "identity", 1);
    let source = Arc::new(Watched::default());
    let first: Arc<dyn LatticeSource> = source.clone();
    let interceptor = vertex.ingest(source).unwrap();
    assert!(interceptor.has_upstream(&first));
    interceptor.complete();
    drop(first);

    // Were the dropped source's allocation free, one of these would take it.
    let fresh: Vec<Arc<dyn LatticeSource>> = (0..256)
        .map(|_| Arc::new(Watched::default()) as Arc<dyn LatticeSource>)
        .collect();
    assert!(fresh.iter().all(|source| !interceptor.has_upstream(source)));
}

#[test]
fn a_claim_taken_from_another_handle_is_refused() {
    let vertex = LatticeVertex::new(&registry(), "foreign-claim", 1);
    let first = vertex.ingest(Arc::new(Watched::default())).unwrap();
    let second = vertex.ingest(Arc::new(Watched::default())).unwrap();
    let mut claim = first.try_acquire().unwrap();

    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        second.request(&mut claim, 1);
    }));

    assert!(refused.is_err());
    first.release(claim);
    assert!(given_back(&second), "the other handle was left alone");
}

/// A source whose plain state is in a `SourceCell`, and whose lifecycle calls set atomics only.
struct Stateful {
    slot: DownstreamSlot,
    state: SourceCell<Vec<u32>>,
    cleared: AtomicBool,
    /// Makes the next `request` stop inside its state until the test lets it go.
    block: AtomicBool,
    inside: Barrier,
    hold: Barrier,
    applied: AtomicUsize,
}

impl Stateful {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            slot: DownstreamSlot::new(),
            state: SourceCell::new(Vec::new()),
            cleared: AtomicBool::new(false),
            block: AtomicBool::new(false),
            inside: Barrier::new(2),
            hold: Barrier::new(2),
            applied: AtomicUsize::new(0),
        })
    }

    /// A lifecycle call from any thread: it sets an atomic and nothing else.
    fn clear(&self) {
        self.cleared.store(true, Ordering::SeqCst);
    }
}

impl LatticeSource for Stateful {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let source: Arc<dyn LatticeSource> = self.clone();
        self.slot.attach(source, downstream);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        let mut state = self.state.enter();
        if self.cleared.swap(false, Ordering::SeqCst) {
            self.applied.fetch_add(state.len(), Ordering::SeqCst);
            state.clear();
        }
        state.push(demand as u32);
        if self.block.swap(false, Ordering::SeqCst) {
            self.inside.wait();
            self.hold.wait();
        }
    }

    fn complete(&self) {
        self.slot.complete();
    }

    fn is_complete(&self) -> bool {
        self.slot.is_complete()
    }
}

#[test]
fn lifecycle_calls_from_another_thread_touch_only_atomics_and_take_effect_on_the_next_request() {
    let vertex = LatticeVertex::new(&registry(), "lifecycle", 1);
    let source = Stateful::new();
    let interceptor = vertex.ingest(source.clone()).unwrap();
    let worker = |interceptor: Arc<UpstreamInterceptor>, requests: usize| {
        thread::spawn(move || {
            let mut claim = interceptor.try_acquire().expect("the handle is free");
            for _ in 0..requests {
                interceptor.request(&mut claim, 1);
            }
            interceptor.release(claim);
        })
    };

    // A clear while a worker is inside `request` waits for the next `request`.
    source.block.store(true, Ordering::SeqCst);
    let first = worker(interceptor.clone(), 2);
    source.inside.wait();
    source.clear();
    assert_eq!(
        source.applied.load(Ordering::SeqCst),
        0,
        "not applied from this thread"
    );
    source.hold.wait();
    first.join().unwrap();
    assert_eq!(
        source.applied.load(Ordering::SeqCst),
        1,
        "applied by the next request"
    );

    // A completion while a worker is inside `request` reaches the receiver at once; the source is
    // let go only after the worker has released it.
    source.block.store(true, Ordering::SeqCst);
    let second = worker(interceptor.clone(), 1);
    source.inside.wait();
    source.complete();
    assert!(interceptor.is_complete());
    assert_eq!(
        Arc::strong_count(&source),
        2,
        "the interceptor still holds the source"
    );
    source.hold.wait();
    second.join().unwrap();
    assert_eq!(Arc::strong_count(&source), 1, "released with the claim");
}

// ---------------------------------------------------------------------------------------------
// The placement policy on a source's pull.

/// A source whose pull hands out the frames it was given, as an ingest sink does, and whose request pushes nothing.
#[derive(Default)]
struct PullSource {
    frames: Mutex<std::collections::VecDeque<FrameBox>>,
}

impl LatticeSource for PullSource {
    fn add_downstream(self: Arc<Self>, _downstream: Arc<dyn LatticeReceiver>) {}

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let mut frames = self.frames.lock().unwrap();
        let mut pulled = 0;
        while pulled < demand {
            match frames.front() {
                Some(frame) if !stop(frame) => {
                    consumer(frames.pop_front().unwrap());
                    pulled += 1;
                }
                _ => break,
            }
        }
        pulled
    }

    fn request(&self, _demand: u64) {}

    fn complete(&self) {}

    fn is_complete(&self) -> bool {
        false
    }
}

/// A vertex with a placement, one active downstream below `receiver`, and a policy that places the frames by id (see the
/// comment in the policy).
fn placing_vertex(
    registry: &Arc<UpstreamRegistry>,
    policy: bool,
    receiver: Arc<dyn LatticeReceiver>,
) -> Arc<LatticeVertex> {
    let vertex = LatticeVertex::with_placement(
        registry,
        "placing",
        1,
        Placement::new(registry),
        |frame, state| route_by_hash(frame, state.len()),
    );
    let edge = LatticeEdge::new(registry, Arc::new(AtomicBool::new(false)));
    edge.add_downstream(receiver);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    if policy {
        // The even ids go to core 1, which the puller (core 0) is not on, and must stay there; the ids 1 and 5 go to the
        // puller's own core; the ids 3 and 9 go to core 1 but may run anywhere.
        // SAFETY: the vertex has no source yet.
        assert!(unsafe {
            vertex.set_placement_policy(|frame, _| {
                let id = frame.header().id_hash();
                let (core, policy) = if id.is_multiple_of(2) {
                    (1, RoutingPolicy::CacheLocal)
                } else if id.is_multiple_of(3) {
                    (1, RoutingPolicy::Anywhere)
                } else {
                    (0, RoutingPolicy::CacheLocal)
                };
                let header = frame.header_mut();
                header.set_origin(Some(CpuInfo {
                    cpu: core,
                    core,
                    socket: 0,
                }));
                header.set_routing_policy(policy);
                true
            })
        });
    }
    vertex
}

/// Keeps the frames that reach it, to hand them back.
#[derive(Default)]
struct Recycler {
    frames: Mutex<Vec<FrameBox>>,
}

impl LatticeTerminal for Recycler {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Recycler {
    fn push(&self, frame: FrameBox) {
        self.frames.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

fn unordered_frame(id: u64) -> FrameBox {
    let mut frame = BenchmarkFrame::new(id, None);
    frame.header_mut().randomize_hash(1);
    frame.into_box()
}

#[test]
fn a_pull_runs_the_frames_placed_on_its_core_and_routes_the_ones_placed_elsewhere() {
    let registry = registry();
    registry.register();
    registry.set_worker_location(0, 0);
    let receiver = TestReceiver::new();
    let vertex = placing_vertex(&registry, true, receiver.clone());
    let source = Arc::new(PullSource::default());
    source
        .frames
        .lock()
        .unwrap()
        .extend((1..=6).map(unordered_frame));
    let interceptor = vertex.ingest(source.clone()).unwrap();
    let mut claim = interceptor.try_acquire().unwrap();
    let mut direct = Vec::new();
    let pulled = interceptor.pull(
        &mut claim,
        &mut |frame| direct.push(frame.header().id_hash()),
        &mut |_| false,
        10,
    );
    assert_eq!(pulled, Some(6));
    // The frames placed on the puller's core, and the one that may run anywhere, reached the fragment's consumer; the
    // even ones, placed on another core and kept there, went through the routing.
    assert_eq!(direct, [1, 3, 5]);
    let mut routed = receiver.received();
    routed.sort_unstable();
    assert_eq!(routed, [2, 4, 6]);
    interceptor.release(claim);
}

#[test]
fn a_pull_whose_thread_did_not_say_where_it_runs_routes_every_frame_that_has_an_origin() {
    let registry = registry();
    registry.register();
    let receiver = TestReceiver::new();
    let vertex = placing_vertex(&registry, true, receiver.clone());
    let source = Arc::new(PullSource::default());
    source
        .frames
        .lock()
        .unwrap()
        .extend((1..=6).map(unordered_frame));
    let interceptor = vertex.ingest(source).unwrap();
    let mut claim = interceptor.try_acquire().unwrap();
    let mut direct = Vec::new();
    interceptor.pull(
        &mut claim,
        &mut |frame| direct.push(frame.header().id_hash()),
        &mut |_| false,
        10,
    );
    assert!(direct.is_empty());
    let mut routed = receiver.received();
    routed.sort_unstable();
    assert_eq!(routed, [1, 2, 3, 4, 5, 6]);
    interceptor.release(claim);
}

#[test]
fn the_policys_return_decides_which_frames_a_pull_may_route() {
    let registry = registry();
    registry.register();
    registry.set_worker_location(0, 0);
    let receiver = TestReceiver::new();
    let vertex = placing_vertex(&registry, false, receiver.clone());
    // SAFETY: the vertex has no source yet.
    assert!(unsafe {
        vertex.set_placement_policy(|frame, _| {
            // Every frame gets an origin on another core, but the policy says it placed only the ones above 3.
            let header = frame.header_mut();
            header.set_origin(Some(CpuInfo {
                cpu: 1,
                core: 1,
                socket: 0,
            }));
            header.set_routing_policy(RoutingPolicy::CacheLocal);
            header.id_hash() > 3
        })
    });
    let source = Arc::new(PullSource::default());
    source
        .frames
        .lock()
        .unwrap()
        .extend((1..=6).map(unordered_frame));
    let interceptor = vertex.ingest(source).unwrap();
    let mut claim = interceptor.try_acquire().unwrap();
    let mut direct = Vec::new();
    interceptor.pull(
        &mut claim,
        &mut |frame| direct.push(frame.header().id_hash()),
        &mut |_| false,
        10,
    );
    assert_eq!(direct, [1, 2, 3]);
    let mut routed = receiver.received();
    routed.sort_unstable();
    assert_eq!(routed, [4, 5, 6]);
    interceptor.release(claim);
}

/// Reading the routing view makes the reading thread a reader of the registry, so a thread that is not one afterwards
/// did not read it.
#[test]
fn with_no_policy_set_a_pull_reads_no_view_and_with_one_it_does() {
    for policy in [false, true] {
        let registry = registry();
        let receiver = TestReceiver::new();
        let vertex = placing_vertex(&registry, policy, receiver.clone());
        let source = Arc::new(PullSource::default());
        source
            .frames
            .lock()
            .unwrap()
            .extend((1..=6).map(unordered_frame));
        let interceptor = vertex.ingest(source).unwrap();
        assert!(!registry.is_reader());
        let mut claim = interceptor.try_acquire().unwrap();
        let mut direct = 0;
        interceptor.pull(&mut claim, &mut |_| direct += 1, &mut |_| false, 10);
        interceptor.release(claim);
        assert_eq!(
            registry.is_reader(),
            policy,
            "a pull reads the routing view exactly when a policy is set"
        );
        assert_eq!(direct + receiver.received().len(), 6);
        if !policy {
            assert_eq!(direct, 6);
        }
    }
}

#[test]
fn without_a_policy_a_pull_hands_every_frame_to_the_fragments_consumer() {
    let registry = registry();
    registry.register();
    let receiver = TestReceiver::new();
    let vertex = placing_vertex(&registry, false, receiver.clone());
    let source = Arc::new(PullSource::default());
    source
        .frames
        .lock()
        .unwrap()
        .extend((1..=6).map(unordered_frame));
    let interceptor = vertex.ingest(source).unwrap();
    let mut claim = interceptor.try_acquire().unwrap();
    let mut direct = Vec::new();
    interceptor.pull(
        &mut claim,
        &mut |frame| direct.push(frame.header().id_hash()),
        &mut |_| false,
        10,
    );
    assert_eq!(direct, [1, 2, 3, 4, 5, 6]);
    assert!(receiver.received().is_empty());
    interceptor.release(claim);
}

/// Counts the allocations of the thread that asks, so that tests running beside it do not disturb the count.
mod counting {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    thread_local! {
        static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) struct Counting;

    // SAFETY: every call is forwarded unchanged to the system allocator; the counter is a thread-local cell.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
            // SAFETY: the caller's contract, forwarded.
            unsafe { System.alloc(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            // SAFETY: the caller's contract, forwarded.
            unsafe { System.dealloc(ptr, layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            let _ = ALLOCATIONS.try_with(|count| count.set(count.get() + 1));
            // SAFETY: the caller's contract, forwarded.
            unsafe { System.realloc(ptr, layout, new_size) }
        }
    }

    pub(super) fn allocations() -> usize {
        ALLOCATIONS.with(Cell::get)
    }
}

#[global_allocator]
static COUNTING: counting::Counting = counting::Counting;

#[test]
fn servicing_live_upstreams_reuses_their_queue_storage() {
    #[derive(Default)]
    struct Handle {
        requested: AtomicUsize,
        pulled: AtomicUsize,
        contended: AtomicBool,
    }

    impl crate::flow_control::UpstreamHandle for Handle {
        fn sequence(&self) -> u64 {
            0
        }

        fn pull(
            &self,
            _claim: &mut Claim,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> Option<u64> {
            self.pulled.fetch_add(demand as usize, Ordering::Relaxed);
            Some(0)
        }

        fn request(&self, _claim: &mut Claim, demand: u64) {
            self.requested.fetch_add(demand as usize, Ordering::Relaxed);
        }

        fn try_acquire(&self) -> Option<Claim> {
            (!self.contended.load(Ordering::Relaxed)).then(|| Claim::new(0))
        }

        fn is_complete(&self) -> bool {
            false
        }
    }

    let before = counting::allocations();
    drop(std::hint::black_box(Box::new(7u64)));
    let control = counting::allocations() - before;
    assert_eq!(control, 1);
    eprintln!("allocation positive control: {control}");

    let mut allocations = 0;
    for (cpu_span, backlog) in [
        (1, 3),
        (4, 254),
        (4, 255),
        (4, 256),
        (4, 257),
        (1, 769),
        (4, 769),
        (255, 769),
        (510, 1025),
        (1024, 2049),
    ] {
        let registry = UpstreamRegistry::with_topology(cpu_span, CpuSet::new());
        registry.register();
        let handles: Vec<_> = (0..backlog)
            .map(|_| {
                let handle = Arc::new(Handle::default());
                registry.add_handle(handle.clone());
                handle
            })
            .collect();
        registry
            .with_thread_queue(|queue| {
                for _ in 0..4_096 {
                    queue.request(1);
                }
                let before = counting::allocations();
                for _ in 0..16_384 {
                    queue.request(1);
                }
                let request_allocations = counting::allocations() - before;
                allocations += request_allocations;
                eprintln!("{backlog} live handles, 16384 request turns: {request_allocations} allocations");

                for _ in 0..4_096 {
                    queue.pull(&mut |_| {}, &mut |_| false, 1);
                    queue.request(1);
                }
                let pulls = || handles.iter().map(|handle| handle.pulled.load(Ordering::Relaxed)).sum::<usize>();
                let pulls_before = pulls();
                let before = counting::allocations();
                for _ in 0..16_384 {
                    queue.pull(&mut |_| {}, &mut |_| false, 1);
                    queue.request(1);
                }
                let mixed_allocations = counting::allocations() - before;
                allocations += mixed_allocations;
                assert_eq!(pulls() - pulls_before, 16_384);
                eprintln!("{backlog} live handles, 16384 pull/request pairs: {mixed_allocations} allocations");
                for handle in &handles {
                    handle.contended.store(true, Ordering::Relaxed);
                }
                for _ in 0..8 {
                    queue.request(1);
                }
                queue.set_acquire_diagnostics_enabled(true);
                let before = counting::allocations();
                for _ in 0..32 {
                    queue.request(1);
                }
                let contended_allocations = counting::allocations() - before;
                allocations += contended_allocations;
                assert_eq!(queue.failed_acquisition_count(), 32 * backlog as u64);
                eprintln!("{backlog} live handles, shuffle window {cpu_span}, 32 contended scans: {contended_allocations} allocations");
            })
            .unwrap();
        assert!(
            handles
                .iter()
                .all(|handle| handle.requested.load(Ordering::Relaxed) > 16)
        );
    }
    assert_eq!(allocations, 0);
}

#[test]
fn mixed_upstream_rotation_reuses_chunks_across_a_full_shuffle() {
    struct Empty(Arc<AtomicUsize>);
    impl crate::flow_control::UpstreamHandle for Empty {
        fn sequence(&self) -> u64 {
            0
        }
        fn pull(
            &self,
            _: &mut Claim,
            _: &mut dyn FnMut(FrameBox),
            _: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> Option<u64> {
            self.0.fetch_add(demand as usize, Ordering::Relaxed);
            Some(0)
        }
        fn request(&self, _: &mut Claim, _: u64) {}
        fn is_complete(&self) -> bool {
            false
        }
    }

    let registry = UpstreamRegistry::with_topology(255, CpuSet::new());
    registry.register();
    let pulls = Arc::new(AtomicUsize::new(0));
    for _ in 0..511 {
        registry.add_handle(Arc::new(Empty(pulls.clone())));
    }
    registry
        .with_thread_queue(|queue| {
            queue.set_pull_bucket_treatment(
                std::num::NonZeroU64::MIN,
                crate::flow_control::PullBucketDivisionMode::Floor,
            );
            // Align the next pull at a partially used queue chunk.
            for _ in 0..254 {
                queue.request(1);
            }
            let mut cycle = || {
                queue.pull(&mut |_| {}, &mut |_| false, 257);
                // Service the pending handle, then rotate across two chunk boundaries.
                for _ in 0..510 {
                    queue.request(1);
                }
            };
            for _ in 0..128 {
                cycle();
            }
            let pulls_before = pulls.load(Ordering::Relaxed);
            let before = counting::allocations();
            for _ in 0..256 {
                cycle();
            }
            assert_eq!(counting::allocations() - before, 0);
            assert_eq!(pulls.load(Ordering::Relaxed) - pulls_before, 256 * 257);
        })
        .unwrap();
}

/// A pull allocates what it did without a policy, which is nothing: placing and routing a pulled frame add no allocation.
#[test]
fn placing_a_pulled_frame_allocates_nothing() {
    fn allocations_of_pulls(policy: bool) -> usize {
        let registry = registry();
        registry.register();
        registry.set_worker_location(0, 0);
        let receiver = Arc::new(Recycler::default());
        receiver.frames.lock().unwrap().reserve(512);
        let vertex = placing_vertex(&registry, policy, receiver.clone());
        let source = Arc::new(PullSource::default());
        source.frames.lock().unwrap().reserve(512);
        let interceptor = vertex.ingest(source.clone()).unwrap();
        let mut pool: Vec<FrameBox> = (1..=512).map(unordered_frame).collect();
        let mut direct: Vec<FrameBox> = Vec::with_capacity(512);
        let mut claim = interceptor.try_acquire().unwrap();
        let mut round = |pool: &mut Vec<FrameBox>, direct: &mut Vec<FrameBox>| {
            source.frames.lock().unwrap().extend(pool.drain(..));
            interceptor.pull(
                &mut claim,
                &mut |frame| direct.push(frame),
                &mut |_| false,
                512,
            );
            // The frames come back: the ones the fragment got, and the ones the routing delivered.
            pool.append(direct);
            pool.append(&mut receiver.frames.lock().unwrap());
        };
        // Warm-up: the first pulls make the worker's queue, grow the buffers.
        for _ in 0..3 {
            round(&mut pool, &mut direct);
        }
        let before = counting::allocations();
        for _ in 0..30 {
            round(&mut pool, &mut direct);
        }
        counting::allocations() - before
    }
    // The counter sees allocations at all.
    let probe = counting::allocations();
    drop(std::hint::black_box(Box::new(7u64)));
    assert!(
        counting::allocations() > probe,
        "the counting allocator is live"
    );
    assert_eq!(allocations_of_pulls(false), 0, "a pull allocates nothing");
    assert_eq!(
        allocations_of_pulls(true),
        0,
        "and placing and routing the frames it pulls allocate nothing"
    );
}

#[test]
fn unique_handles_preserves_order_and_deduplicates_across_many_downstreams() {
    let registry = registry();
    let empty = Table::empty(0);
    assert_eq!(empty.unique_handles().count(), 0);

    let count = if cfg!(miri) { 32 } else { 256 };
    let nodes: Vec<Arc<dyn LatticeNode>> = (0..count)
        .map(|_| {
            let (edge, _) = receiving_edge(&registry);
            edge as Arc<dyn LatticeNode>
        })
        .collect();

    // Map each node twice across non-adjacent ids, with interleaved None slots.
    let total_slots = count * 3;
    let mut handles = vec![None; total_slots];
    for (index, node) in nodes.iter().enumerate() {
        let first_id = index * 2;
        let duplicate_id = total_slots - 1 - index;
        handles[first_id] = Some(node.clone());
        handles[duplicate_id] = Some(node.clone());
    }
    let mappings = (0..total_slots)
        .filter(|&id| handles[id].is_some())
        .collect();
    let table = Table::materialize(mappings, total_slots, &handles);

    let yielded: Vec<usize> = table
        .unique_handles()
        .map(|handle| key(handle.edge()))
        .collect();
    let expected: Vec<usize> = nodes.iter().map(|node| key(node.edge())).collect();
    assert_eq!(yielded, expected);
}

#[test]
fn multi_hop_concrete_dispatch_routes_to_cache_and_handles_close_and_custom_nodes() {
    use crate::config::{CacheConfig, CloneConfig};
    use crate::control_plane::{CacheDirectory, ControlPlaneCache};
    use euhedral_hardware_utils::topology::source::{
        CoreKind, LogicalCpu, TopologyInput, normalize,
    };

    let registry = registry();
    let topology = normalize(TopologyInput {
        provider: "linux".to_string(),
        cpus: vec![LogicalCpu {
            id: 0,
            socket_key: "linux:package:0000000000".to_string(),
            die_key: "linux:die:0000000000".to_string(),
            core_key: "linux:core:0000000000".to_string(),
            kind: CoreKind::Unknown,
        }],
        caches: Vec::new(),
    })
    .unwrap();
    let directory = CacheDirectory::new(registry.clone(), topology);
    let clone =
        CloneConfig::new("shard", 0, CpuSet::range(0, 1)).with_cache_directory(directory.clone());

    // Shape A: global Vertex -> shard Vertex -> Edge -> ControlPlaneCache.
    let cache_a = ControlPlaneCache::new(&CacheConfig::default(), &clone, 0, false, &directory);
    let leaf_edge_a = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    cache_a.attach(&leaf_edge_a);
    let shard_a = LatticeVertex::new(&registry, "shard-a", 1);
    assert!(map(&shard_a, &[0], &[Some(leaf_edge_a.clone())]));

    // Shape B: global Vertex -> socket Edge -> shard Vertex -> core Edge -> ControlPlaneCache.
    let cache_b = ControlPlaneCache::new(&CacheConfig::default(), &clone, 0, false, &directory);
    let leaf_edge_b = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    cache_b.attach(&leaf_edge_b);
    let shard_b = LatticeVertex::with_router(&registry, "shard-b", 1, Router::ShardCore, None);
    assert!(map(&shard_b, &[0], &[Some(leaf_edge_b.clone())]));
    let socket_edge_b = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    socket_edge_b.add_downstream_node(shard_b.clone());

    // Custom LatticeNode that inherits the default `fast_node_erased() -> None` fallback.
    struct CustomNode {
        edge: LatticeEdge,
        receiver: Arc<TestReceiver>,
    }

    impl LatticeNode for CustomNode {
        fn edge(&self) -> &LatticeEdge {
            &self.edge
        }
        fn push(&self, frame: FrameBox) {
            self.receiver.push(frame);
        }
        fn on_error(&self, error: Failure) {
            self.receiver.on_error(error);
        }
        fn close(&self) {
            self.edge.close_edge();
        }
        fn is_closed(&self) -> bool {
            self.edge.is_edge_closed()
        }
    }

    let custom_receiver = TestReceiver::new();
    let custom_node: Arc<CustomNode> = Arc::new_cyclic(|this: &Weak<CustomNode>| CustomNode {
        edge: LatticeEdge::for_node(&registry, Arc::new(AtomicBool::new(false)), this.clone()),
        receiver: custom_receiver.clone(),
    });

    // Global vertex selects slot by frame id % 3: 0 -> shard_a, 1 -> socket_edge_b, 2 -> custom.
    let global = LatticeVertex::with_routing(&registry, "global", 3, |frame, state| {
        (frame.header().id_hash() as usize) % state.len()
    });
    assert!(map(
        &global,
        &[0, 1, 2],
        &[
            Some(shard_a.clone()),
            Some(socket_edge_b.clone()),
            Some(custom_node.clone()),
        ]
    ));

    // Push through all three paths (registered as a full reader to exercise full-view reuse).
    registry.register_reader();
    global.push(frame(0));
    global.push(frame(1));
    global.push(frame(2));

    let mut ids_a = Vec::new();
    cache_a.greedy(|f| ids_a.push(f.header().id_hash()), 8);
    assert_eq!(ids_a, [0]);

    let mut ids_b = Vec::new();
    cache_b.greedy(|f| ids_b.push(f.header().id_hash()), 8);
    assert_eq!(ids_b, [1]);

    assert_eq!(custom_receiver.received(), [2]);

    // Errors still propagate to the custom node.
    global.on_error("upstream failure".into());
    assert_eq!(custom_receiver.errors(), ["upstream failure"]);

    // Closing the child shard drops frames routed to it plainly (alive or killed).
    shard_a.close();
    let counts = Arc::new(LifecycleCounts::default());
    global.push(LifecycleFrame::new(3, &counts));
    global.push(LifecycleFrame::killed(5, &counts));
    counts.assert_plainly_dropped(2);

    // Closing the leaf edge drops frames routed to it plainly (alive or killed).
    leaf_edge_b.close_edge();
    let counts_b = Arc::new(LifecycleCounts::default());
    global.push(LifecycleFrame::new(4, &counts_b));
    global.push(LifecycleFrame::killed(6, &counts_b));
    counts_b.assert_plainly_dropped(2);

    registry.remove_reader();
}

#[test]
fn depth_three_vertex_graph_uses_iterative_fallback_without_error() {
    let registry = registry();
    let (leaf_edge, receiver) = receiving_edge(&registry);
    let level3 = LatticeVertex::new(&registry, "level-3", 1);
    assert!(map(&level3, &[0], &[Some(leaf_edge.clone())]));
    let level2 = LatticeVertex::new(&registry, "level-2", 1);
    assert!(map(&level2, &[0], &[Some(level3.clone())]));
    let level1 = LatticeVertex::new(&registry, "level-1", 1);
    assert!(map(&level1, &[0], &[Some(level2.clone())]));

    level1.push(frame(42));
    assert_eq!(receiver.received(), [42]);

    level3.close();
    let counts = Arc::new(LifecycleCounts::default());
    level1.push(LifecycleFrame::new(43, &counts));
    level1.push(LifecycleFrame::killed(44, &counts));
    counts.assert_plainly_dropped(2);
}

#[test]
fn concrete_upstream_dispatch_handles_queue_array_single_use_and_custom_sources() {
    use crate::ingest::{ArrayIngestSink, IngestSink, QueueIngestSink, SingleUseSource};

    let registry = registry();
    registry.register();
    let (edge, receiver) = receiving_edge(&registry);
    let vertex = LatticeVertex::new(&registry, "fast-upstream", 1);
    assert!(map(&vertex, &[0], &[Some(edge)]));

    // 1. QueueIngestSink (QueueSource): pull with stop predicate, then request remaining.
    let queue_sink = QueueIngestSink::new();
    for id in [10, 20, 30, 40] {
        assert!(queue_sink.offer(frame(id)).is_ok());
    }
    let _queue_interceptor = vertex.ingest(queue_sink.delegate()).unwrap();

    // 2. ArrayIngestSink (QueueSource with Exhausted ending): completes once drained.
    let array_sink = ArrayIngestSink::new([frame(100), frame(101)]);
    let array_interceptor = vertex.ingest(array_sink.delegate()).unwrap();

    // 3. SingleUseSource: pull stops on matching frame, then request delivers and completes.
    let single_source = SingleUseSource::wrap(frame(200));
    let single_interceptor = vertex.ingest(single_source.clone()).unwrap();

    // 4. Custom LatticeSource (inherits default `fast_source_erased() -> None`).
    let custom_source = Arc::new(PullSource {
        frames: Mutex::new([frame(300), frame(301)].into()),
    });
    let _custom_interceptor = vertex.ingest(custom_source.clone()).unwrap();

    // Pull across all 4 handles (4 buckets of 2048) with stop predicate matching id == 30 or 200.
    let mut pulled = Vec::new();
    let count = registry
        .with_thread_queue(|queue| {
            queue.pull_generic(
                |f| pulled.push(f.header().id_hash()),
                |f| matches!(f.header().id_hash(), 30 | 200),
                4 * 2048,
            )
        })
        .unwrap();
    pulled.sort_unstable();
    assert_eq!(count, 6);
    assert_eq!(pulled, [10, 20, 100, 101, 300, 301]);
    assert!(array_sink.is_complete());
    assert!(array_interceptor.is_complete());
    assert!(!single_source.is_complete());

    // Request remaining frames (30, 40 from QueueIngestSink and 200 from SingleUseSource).
    registry
        .with_thread_queue(|queue| {
            queue.request(4 * 2048);
        })
        .unwrap();
    let mut received = receiver.received();
    received.sort_unstable();
    assert_eq!(received, [30, 40, 200]);
    assert!(single_source.is_complete());
    assert!(single_interceptor.is_complete());
}

#[test]
fn request_serving_pushed_preserves_last_push_decides_and_panic_containment() {
    use crate::ingest::{IngestSink, QueueIngestSink, SingleUseSource};

    // Custom source that pushes one routable frame, closes the vertex so the second push is
    // unroutable, and verifies productivity reflects the last push (unproductive).
    struct TwoPushSource {
        downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
        vertex: Arc<LatticeVertex>,
    }

    impl LatticeSource for TwoPushSource {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            *self.downstream.lock().unwrap() = Some(downstream.clone());
            downstream.add_upstream(self);
        }
        fn pull(
            &self,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> u64 {
            0
        }
        fn request(&self, _demand: u64) {
            if let Some(downstream) = self.downstream.lock().unwrap().clone() {
                downstream.push(frame(1));
                {
                    let _cold = HotScope::leave();
                    self.vertex.close();
                }
                downstream.push(frame(2));
            }
        }
        fn complete(&self) {}
        fn is_complete(&self) -> bool {
            false
        }
    }

    let registry = registry();
    registry.register();
    let (edge, receiver) = receiving_edge(&registry);
    let vertex = LatticeVertex::new(&registry, "last-push", 1);
    assert!(map(&vertex, &[0], &[Some(edge)]));

    let source = Arc::new(TwoPushSource {
        downstream: Mutex::new(None),
        vertex: vertex.clone(),
    });
    let _interceptor = vertex.ingest(source).unwrap();

    let productive = registry
        .with_thread_queue(|queue| {
            queue.request(4);
            queue.productive_handle_count()
        })
        .unwrap();
    assert_eq!(receiver.received(), [1]);
    assert_eq!(
        productive, 0,
        "last push was unroutable so the handle is classified nonproductive"
    );

    // ES-9 panic containment on built-in QueueSource and SingleUseSource during pull.
    let panic_registry = UpstreamRegistry::with_topology(4, CpuSet::new());
    let (edge, _) = receiving_edge(&panic_registry);
    let vertex = LatticeVertex::new(&panic_registry, "panic-containment", 1);
    assert!(map(&vertex, &[0], &[Some(edge)]));

    let queue_sink = QueueIngestSink::new();
    assert!(queue_sink.offer(frame(1)).is_ok());
    let queue_interceptor = vertex.ingest(queue_sink.delegate()).unwrap();

    let single = SingleUseSource::wrap(frame(2));
    let single_interceptor = vertex.ingest(single.clone()).unwrap();

    let mut claim_q = queue_interceptor.try_acquire().unwrap();
    let pulled_q = queue_interceptor.pull_direct(
        &mut claim_q,
        &mut |_| panic!("consumer boom"),
        &mut |_| false,
        1,
    );
    queue_interceptor.release(claim_q);
    assert_eq!(pulled_q, None);
    assert!(queue_interceptor.is_complete());

    let mut claim_s = single_interceptor.try_acquire().unwrap();
    let pulled_s =
        single_interceptor.pull_direct(&mut claim_s, &mut |_| {}, &mut |_| panic!("stop boom"), 1);
    single_interceptor.release(claim_s);
    assert_eq!(pulled_s, None);
    assert!(single_interceptor.is_complete());
    assert!(single.is_complete());
}

#[test]
fn active_fast_routes_sparse_downstream_ids_for_builtin_and_custom_routers() {
    let registry = registry();
    registry.register_reader();
    let (e1, r1) = receiving_edge(&registry);
    let (e3, r3) = receiving_edge(&registry);

    // Sparse active slots [1, 3] out of downstream_count = 5 on ByHash.
    let by_hash = LatticeVertex::new(&registry, "sparse-hash", 5);
    assert!(map(
        &by_hash,
        &[3, 1],
        &[None, Some(e1.clone()), None, Some(e3.clone()), None]
    ));
    for id in 0..32_u64 {
        by_hash.push(frame(id));
    }
    assert_eq!(r1.received().len() + r3.received().len(), 32);

    // Custom router selecting active index 1 routes directly to sparse slot 3.
    let (c1, cr1) = receiving_edge(&registry);
    let (c3, cr3) = receiving_edge(&registry);
    let custom = LatticeVertex::with_routing(&registry, "sparse-custom", 5, |_, _| 1);
    assert!(map(
        &custom,
        &[1, 3],
        &[None, Some(c1), None, Some(c3), None]
    ));
    custom.push(frame(77));
    assert!(cr1.received().is_empty());
    assert_eq!(cr3.received(), [77]);

    registry.remove_reader();
}

#[test]
fn ingest_refuses_wrapper_that_attaches_inner_source() {
    for propagate_complete in [true, false] {
        let registry = registry();
        let vertex = LatticeVertex::new(&registry, "wrapper", 1);
        let inner = Arc::new(LatticeHotSource::new());
        let wrapper = DelegatingWrapper::new(inner.clone(), propagate_complete);

        assert_eq!(
            vertex.ingest(wrapper.clone()).err(),
            Some(IngestError::SourceRefused),
            "propagate_complete={propagate_complete}"
        );
        assert!(wrapper.is_complete());
        assert!(inner.is_complete());
        assert_eq!(
            registry.upstream_handle_count(),
            0,
            "no handle may leak when ingest refuses a mismatched source"
        );
    }

    // A standard self-attaching source still succeeds.
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "self-attach", 1);
    let source = Arc::new(LatticeHotSource::new());
    let interceptor = vertex.ingest(source.clone()).unwrap();
    let upstream: Arc<dyn LatticeSource> = source;
    assert!(interceptor.has_upstream(&upstream));
    assert_eq!(registry.upstream_handle_count(), 1);
}

#[test]
fn hand_off_spawn_failure_panics_without_running_retirements_inline() {
    let ran = Arc::new(AtomicBool::new(false));
    let seen_name = Arc::new(Mutex::new(None));
    let ran_flag = ran.clone();
    let name_slot = seen_name.clone();

    let outcome = panic::catch_unwind(AssertUnwindSafe(move || {
        hand_off_with(
            "fail",
            vec![Box::new(move || {
                ran_flag.store(true, Ordering::SeqCst);
            })],
            move |thread_name, _task| {
                *name_slot.lock().unwrap() = Some(thread_name);
                Err(io::Error::other("simulated spawn failure"))
            },
        );
    }));

    assert!(
        outcome.is_err(),
        "spawn failure must panic when not unwinding"
    );
    assert_eq!(seen_name.lock().unwrap().as_deref(), Some("fail-retire"));
    assert!(
        !ran.load(Ordering::SeqCst),
        "retirements must never run inline when spawn fails"
    );
}

#[test]
fn hand_off_spawn_failure_while_unwinding_does_not_abort_or_run_inline() {
    struct Guard {
        ran: Arc<AtomicBool>,
        dropped: Arc<AtomicBool>,
    }

    impl Drop for Guard {
        fn drop(&mut self) {
            let ran = self.ran.clone();
            hand_off_with(
                "unwind",
                vec![Box::new(move || {
                    ran.store(true, Ordering::SeqCst);
                })],
                |_thread_name, _task| Err(io::Error::other("simulated spawn failure")),
            );
            self.dropped.store(true, Ordering::SeqCst);
        }
    }

    let ran = Arc::new(AtomicBool::new(false));
    let dropped = Arc::new(AtomicBool::new(false));
    let guard = Guard {
        ran: ran.clone(),
        dropped: dropped.clone(),
    };

    let outcome = panic::catch_unwind(AssertUnwindSafe(move || {
        let _guard = guard;
        panic!("outer panic");
    }));

    assert!(
        outcome.is_err(),
        "outer panic unwinds cleanly without aborting"
    );
    assert!(dropped.load(Ordering::SeqCst));
    assert!(
        !ran.load(Ordering::SeqCst),
        "retirements must never run inline while unwinding"
    );
}

#[test]
fn dropping_vertex_with_live_interceptor_does_not_leak_and_stops_external_push() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "drop-live-interceptor", 1);
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    let edge_weak = Arc::downgrade(&edge);
    drop(edge);
    let source = Arc::new(DeferredSource::default());
    let interceptor = vertex.ingest(source).unwrap();

    // External push routes while the vertex is open.
    interceptor.push(frame(10));
    assert_eq!(receiver.received(), [10]);

    // Dropping the vertex without calling close() must not leak it or its downstreams even while
    // the interceptor stays alive, and subsequent external pushes drop plainly without routing.
    let weak = Arc::downgrade(&vertex);
    drop(vertex);
    assert!(
        weak.upgrade().is_none(),
        "UpstreamInterceptor must not keep LatticeVertex alive"
    );
    assert!(
        edge_weak.upgrade().is_none(),
        "dropping LatticeVertex must release downstreams immediately"
    );

    let counts = Arc::new(LifecycleCounts::default());
    interceptor.push(LifecycleFrame::new(11, &counts));
    interceptor.push(LifecycleFrame::killed(12, &counts));
    assert_eq!(receiver.received(), [10]);
    counts.assert_plainly_dropped(2);
}

#[test]
fn external_interceptor_push_routes_while_open_and_stops_after_close() {
    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "external-push-close", 1);
    let (edge, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0], &[node(&edge)]));
    let source = Arc::new(DeferredSource::default());
    let interceptor = vertex.ingest(source).unwrap();

    interceptor.push(frame(1));
    interceptor.push(frame(2));
    assert_eq!(receiver.received(), [1, 2]);

    vertex.close();

    let counts = Arc::new(LifecycleCounts::default());
    interceptor.push(LifecycleFrame::new(3, &counts));
    interceptor.push(LifecycleFrame::killed(4, &counts));
    assert_eq!(receiver.received(), [1, 2]);
    counts.assert_plainly_dropped(2);
}

#[test]
fn a_reserved_mapping_is_accepted_when_close_wins_publication() {
    struct ClosingChild {
        edge: Arc<LatticeEdge>,
        vertex: Weak<LatticeVertex>,
        close_started: AtomicBool,
    }

    impl LatticeNode for ClosingChild {
        fn edge(&self) -> &LatticeEdge {
            if let Some(vertex) = self.vertex.upgrade()
                && !self.close_started.load(Ordering::Acquire)
            {
                let reserved = vertex.book.lock().references.contains_key(&key(&self.edge));
                if reserved && !self.close_started.swap(true, Ordering::AcqRel) {
                    vertex.close();
                }
            }
            &self.edge
        }

        fn push(&self, frame: FrameBox) {
            self.edge.push(frame);
        }

        fn on_error(&self, error: Failure) {
            self.edge.on_error(error);
        }

        fn close(&self) {
            self.edge.close();
        }

        fn is_closed(&self) -> bool {
            self.edge.is_edge_closed()
        }
    }

    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "close-during-remap", 1);
    let (edge, _) = receiving_edge(&registry);
    let child = Arc::new(ClosingChild {
        edge: edge.clone(),
        vertex: Arc::downgrade(&vertex),
        close_started: AtomicBool::new(false),
    });
    assert!(map(&vertex, &[0], &[Some(child)]));
    assert!(vertex.is_closed());
    assert!(edge.is_closed());
    assert!(vertex.hold_routing().is_empty());
}

#[test]
fn closing_a_draining_vertex_releases_an_attaching_source() {
    struct ClosingSource {
        vertex: Weak<LatticeVertex>,
        completed: AtomicBool,
    }

    impl LatticeSource for ClosingSource {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            self.vertex
                .upgrade()
                .expect("live attaching vertex")
                .close();
            downstream.add_upstream(self);
        }

        fn pull(
            &self,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> u64 {
            0
        }

        fn request(&self, _demand: u64) {}

        fn complete(&self) {
            self.completed.store(true, Ordering::Release);
        }

        fn is_complete(&self) -> bool {
            self.completed.load(Ordering::Acquire)
        }
    }

    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "close-while-draining", 1);
    vertex.set_drain(true);
    let source = Arc::new(ClosingSource {
        vertex: Arc::downgrade(&vertex),
        completed: AtomicBool::new(false),
    });
    let (finished, result) = mpsc::channel();
    let attaching = thread::spawn({
        let vertex = vertex.clone();
        let source = source.clone();
        move || finished.send(vertex.ingest(source).err()).unwrap()
    });
    let result = result.recv_timeout(HANG);
    vertex.set_drain(false);
    attaching.join().unwrap();

    assert_eq!(
        result.expect("the attaching source did not settle after close"),
        Some(IngestError::Closed)
    );
    assert!(source.is_complete());
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn a_panicking_close_payload_cannot_interrupt_other_downstream_closes() {
    struct PanickingPayload;

    impl Drop for PanickingPayload {
        fn drop(&mut self) {
            panic!("the close payload failed during disposal");
        }
    }

    struct BrokenReceiver;

    impl LatticeTerminal for BrokenReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for BrokenReceiver {
        fn push(&self, _frame: FrameBox) {}

        fn on_complete(&self) {
            panic::panic_any(PanickingPayload);
        }

        fn on_error(&self, _error: Failure) {}
    }

    let registry = registry();
    let vertex = LatticeVertex::new(&registry, "close-payload", 2);
    let broken = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    broken.add_downstream(Arc::new(BrokenReceiver));
    let (ordinary, receiver) = receiving_edge(&registry);
    assert!(map(&vertex, &[0, 1], &[node(&broken), node(&ordinary)]));
    let (retired, after_close) = counter();

    vertex.close_after_routes_retire(after_close);

    assert!(receiver.is_completed());
    assert_eq!(retired.load(Ordering::Acquire), 1);
}
