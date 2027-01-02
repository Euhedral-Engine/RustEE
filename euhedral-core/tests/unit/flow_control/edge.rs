use super::*;
use crate::flow_control::Claim;
use crate::flow_control::testing::{LifecycleCounts, LifecycleFrame, TestReceiver, frame};
use euhedral_hardware_utils::util::CpuSet;
use std::sync::Mutex;
use std::sync::atomic::AtomicU64;
use std::thread;
use std::time::Duration;

#[derive(Default)]
struct Handle {
    requested: AtomicU64,
    pulled: AtomicU64,
}

impl UpstreamHandle for Handle {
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
        self.pulled.fetch_add(demand, Ordering::Relaxed);
        Some(demand)
    }

    fn request(&self, _claim: &mut Claim, demand: u64) {
        self.requested.fetch_add(demand, Ordering::Relaxed);
    }

    fn is_complete(&self) -> bool {
        false
    }
}

fn registry() -> Arc<UpstreamRegistry> {
    UpstreamRegistry::with_topology(4, CpuSet::new())
}

fn edge(registry: &Arc<UpstreamRegistry>) -> Arc<LatticeEdge> {
    LatticeEdge::new(registry, Arc::new(AtomicBool::new(false)))
}

/// An edge whose registry has a registered handle on this thread.
fn served() -> (Arc<LatticeEdge>, Arc<Handle>) {
    let registry = registry();
    registry.register();
    let handle = Arc::new(Handle::default());
    let edge = edge(&registry);
    edge.add_upstream_handle(handle.clone());
    (edge, handle)
}

fn pull(edge: &LatticeEdge, demand: u64) -> u64 {
    edge.pull(&mut |_| {}, &mut |_| false, demand)
}

fn node(edge: &Arc<LatticeEdge>) -> Arc<dyn LatticeNode> {
    edge.clone()
}

#[test]
fn pushes_and_errors_reach_the_receiver() {
    let edge = edge(&registry());
    let receiver = TestReceiver::new();
    edge.add_downstream(receiver.clone());

    edge.push(frame(1));
    edge.on_error("boom".into());

    assert_eq!(receiver.received(), [1]);
    assert_eq!(receiver.errors(), ["boom"]);
}

#[test]
fn a_frame_without_a_downstream_is_dropped_plainly() {
    let edge = edge(&registry());
    let counts = Arc::new(LifecycleCounts::default());
    edge.push(LifecycleFrame::new(2, &counts));
    edge.push(LifecycleFrame::killed(3, &counts));
    edge.on_error("ignored".into());
    counts.assert_plainly_dropped(2);
}

#[test]
fn closing_completes_and_detaches_the_receiver_once() {
    let edge = edge(&registry());
    let receiver = TestReceiver::new();
    edge.add_downstream(receiver.clone());

    assert!(edge.close_edge());
    assert!(receiver.is_completed());
    assert!(edge.is_closed());
    receiver.completed.store(false, Ordering::Release);
    edge.close();
    assert!(!receiver.is_completed());

    let counts = Arc::new(LifecycleCounts::default());
    edge.push(LifecycleFrame::new(3, &counts));
    edge.push(LifecycleFrame::killed(4, &counts));
    assert!(receiver.received().is_empty());
    counts.assert_plainly_dropped(2);
}

#[test]
fn demand_reaches_the_upstream_handles() {
    let (edge, handle) = served();
    edge.request(5);
    assert_eq!(pull(&edge, 7), 7);
    assert_eq!(handle.requested.load(Ordering::Relaxed), 5);
    assert_eq!(handle.pulled.load(Ordering::Relaxed), 7);
}

#[test]
fn zero_demand_is_ignored() {
    let (edge, handle) = served();
    edge.request(0);
    assert_eq!(pull(&edge, 0), 0);
    assert_eq!(handle.requested.load(Ordering::Relaxed), 0);
    assert_eq!(handle.pulled.load(Ordering::Relaxed), 0);
}

#[test]
fn a_draining_or_closed_edge_ignores_demand() {
    let (edge, handle) = served();
    edge.drain_flag().store(true, Ordering::Release);
    edge.request(5);
    assert_eq!(pull(&edge, 5), 0);

    edge.drain_flag().store(false, Ordering::Release);
    edge.close_edge();
    edge.request(5);
    assert_eq!(pull(&edge, 5), 0);

    assert_eq!(handle.requested.load(Ordering::Relaxed), 0);
    assert_eq!(handle.pulled.load(Ordering::Relaxed), 0);
}

#[test]
fn demand_climbs_through_the_parents() {
    let (parent, handle) = served();
    let child = edge(parent.registry());
    child.set_parent(Some(&node(&parent)));

    child.request(3);
    assert_eq!(pull(&child, 4), 4);
    assert_eq!(handle.requested.load(Ordering::Relaxed), 3);

    parent.drain_flag().store(true, Ordering::Release);
    child.request(3);
    assert_eq!(pull(&child, 4), 0, "a draining parent stops the demand");
    assert_eq!(handle.requested.load(Ordering::Relaxed), 3);
}

#[test]
fn parents_can_be_set_cleared_and_outlived() {
    let registry = registry();
    let child = edge(&registry);
    let parent = edge(&registry);
    child.set_parent(Some(&node(&parent)));
    assert!(Arc::ptr_eq(&child.parent().unwrap(), &node(&parent)));

    child.set_parent(None);
    assert!(child.parent().is_none());

    child.set_parent(Some(&node(&parent)));
    drop(parent);
    assert!(child.parent().is_none(), "the parent is held weakly");
}

#[test]
#[should_panic(expected = "share one upstream registry")]
fn edges_of_different_registries_cannot_link() {
    let child = edge(&registry());
    child.set_parent(Some(&node(&edge(&registry()))));
}

#[test]
fn an_edge_keeps_its_parent_when_offered_itself() {
    let registry = registry();
    let child = edge(&registry);
    let parent = node(&edge(&registry));
    child.set_parent(Some(&parent));
    let itself = node(&child);

    let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        child.set_parent(Some(&itself));
    }));

    assert!(rejected.is_err());
    assert!(Arc::ptr_eq(&child.parent().unwrap(), &parent));
}

#[test]
fn a_branch_stays_open_for_a_receiver_when_its_tip_is_offered_itself() {
    let registry = registry();
    let top = edge(&registry);
    let tip = edge(&registry);
    top.add_downstream_node(tip.clone());

    let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        top.add_downstream_node(tip.clone());
    }));

    assert!(rejected.is_err());
    assert!(Arc::ptr_eq(&tip.parent().unwrap(), &node(&top)));
    let receiver = TestReceiver::new();
    top.add_downstream(receiver.clone());
    top.push(frame(1));
    assert_eq!(receiver.received(), [1]);
}

#[test]
fn a_second_receiver_is_rejected() {
    let edge = edge(&registry());
    let first = TestReceiver::new();
    let second = TestReceiver::new();
    edge.add_downstream(first.clone());
    edge.add_downstream(second.clone());

    assert_eq!(second.errors(), ["the branch already ends in a receiver"]);
    edge.push(frame(1));
    assert_eq!(first.received(), [1]);
    assert!(second.received().is_empty());
}

#[test]
fn nodes_extend_the_branch_and_receivers_land_at_its_floor() {
    let registry = registry();
    let top = edge(&registry);
    let middle = edge(&registry);
    let bottom = edge(&registry);
    top.add_downstream_node(middle.clone());
    top.add_downstream_node(bottom.clone());
    let receiver = TestReceiver::new();
    top.add_downstream(receiver.clone());

    assert!(Arc::ptr_eq(&middle.parent().unwrap(), &node(&top)));
    assert!(Arc::ptr_eq(&bottom.parent().unwrap(), &node(&middle)));
    assert!(receiver.errors().is_empty());
    top.push(frame(9));
    assert_eq!(receiver.received(), [9]);
}

#[test]
fn a_node_below_a_receiver_is_told_of_the_error() {
    let registry = registry();
    let edge = edge(&registry);
    edge.add_downstream(TestReceiver::new());
    let late = self::edge(&registry);
    let receiver = TestReceiver::new();
    late.add_downstream(receiver.clone());

    edge.add_downstream_node(late.clone());

    assert_eq!(receiver.errors(), ["the branch already ends in a receiver"]);
    assert!(late.parent().is_none());
}

#[test]
fn handles_count_until_removed_and_reach_linked_edges() {
    let registry = registry();
    registry.register();
    let parent = edge(&registry);
    let child = edge(&registry);
    let handle = Arc::new(Handle::default());
    child.add_upstream_handle(handle.clone());
    assert_eq!(registry.upstream_handle_count(), 1);

    child.set_parent(Some(&node(&parent)));
    parent.request(2);
    assert_eq!(handle.requested.load(Ordering::Relaxed), 2);

    registry.remove_handle();
    assert_eq!(registry.upstream_handle_count(), 0);
}

#[test]
fn adding_a_handle_waits_for_the_drain_to_end() {
    let registry = registry();
    let edge = edge(&registry);
    edge.drain_flag().store(true, Ordering::Release);

    let adder = {
        let edge = edge.clone();
        thread::spawn(move || edge.add_upstream_handle(Arc::new(Handle::default())))
    };
    thread::sleep(Duration::from_millis(20));
    assert_eq!(registry.upstream_handle_count(), 0);

    edge.drain_flag().store(false, Ordering::Release);
    adder.join().unwrap();
    assert_eq!(registry.upstream_handle_count(), 1);
}

#[test]
fn a_root_edge_retires_at_once() {
    let edge = edge(&registry());
    let ran = Arc::new(AtomicBool::new(false));
    let flag = ran.clone();
    edge.defer_retirement(Box::new(move || flag.store(true, Ordering::Release)));
    assert!(ran.load(Ordering::Acquire));
}

/// A node that records which children asked it to defer their retirement.
struct Deferring {
    edge: LatticeEdge,
    children: Mutex<Vec<usize>>,
    deferred: Mutex<Vec<Retirement>>,
}

impl LatticeNode for Deferring {
    fn edge(&self) -> &LatticeEdge {
        &self.edge
    }
    fn push(&self, frame: FrameBox) {
        self.edge.push_downstream(frame);
    }
    fn on_error(&self, error: Failure) {
        self.edge.error_downstream(error);
    }
    fn close(&self) {
        self.edge.close_edge();
    }
    fn is_closed(&self) -> bool {
        self.edge.is_edge_closed()
    }
    fn defer_child_retirement(&self, child: &LatticeEdge, action: Retirement) {
        self.children
            .lock()
            .unwrap()
            .push(child as *const LatticeEdge as usize);
        self.deferred.lock().unwrap().push(action);
    }
}

#[test]
fn retirement_is_deferred_by_the_nearest_node_that_tracks_children() {
    let registry = registry();
    let tracker: Arc<Deferring> = Arc::new_cyclic(|this: &Weak<Deferring>| Deferring {
        edge: LatticeEdge::for_node(&registry, Arc::new(AtomicBool::new(false)), this.clone()),
        children: Mutex::new(Vec::new()),
        deferred: Mutex::new(Vec::new()),
    });
    let middle = edge(&registry);
    let leaf = edge(&registry);
    tracker.edge().add_downstream_node(middle.clone());
    middle.add_downstream_node(leaf.clone());

    let ran = Arc::new(AtomicBool::new(false));
    let flag = ran.clone();
    leaf.defer_retirement(Box::new(move || flag.store(true, Ordering::Release)));

    assert!(!ran.load(Ordering::Acquire));
    assert_eq!(
        *tracker.children.lock().unwrap(),
        [&*middle as *const LatticeEdge as usize],
        "a plain edge defers as its parent's child"
    );
    for action in tracker.deferred.lock().unwrap().drain(..) {
        action();
    }
    assert!(ran.load(Ordering::Acquire));
}

/// Counts the frames it receives and the times it is told the edge completed.
#[derive(Default)]
struct Told {
    pushed: std::sync::atomic::AtomicUsize,
    completions: std::sync::atomic::AtomicUsize,
}

impl crate::generics::LatticeTerminal for Told {
    fn add_upstream(&self, _upstream: Arc<dyn crate::generics::LatticeSource>) {}
}

impl LatticeReceiver for Told {
    fn push(&self, _frame: FrameBox) {
        self.pushed.fetch_add(1, Ordering::SeqCst);
    }
    fn on_complete(&self) {
        self.completions.fetch_add(1, Ordering::SeqCst);
    }
    fn on_error(&self, _error: Failure) {}
}

#[cfg(not(miri))]
const ROUNDS: usize = 2_000;
#[cfg(miri)]
const ROUNDS: usize = 20;

#[test]
fn close_while_pushing_drops_or_delivers_every_frame() {
    #[derive(Default)]
    struct Holding {
        kept: Mutex<Vec<FrameBox>>,
        completions: std::sync::atomic::AtomicUsize,
    }
    impl crate::generics::LatticeTerminal for Holding {
        fn add_upstream(&self, _upstream: Arc<dyn crate::generics::LatticeSource>) {}
    }
    impl LatticeReceiver for Holding {
        fn push(&self, frame: FrameBox) {
            self.kept.lock().unwrap().push(frame);
        }
        fn on_complete(&self) {
            self.completions.fetch_add(1, Ordering::SeqCst);
        }
        fn on_error(&self, _error: Failure) {}
    }

    for _ in 0..ROUNDS / 10 {
        let edge = edge(&registry());
        let held = Arc::new(Holding::default());
        edge.add_downstream(held.clone());
        let counts = Arc::new(LifecycleCounts::default());
        let pushers: Vec<_> = (0..3)
            .map(|pusher| {
                let (edge, counts) = (edge.clone(), counts.clone());
                thread::spawn(move || {
                    for id in 0..50_u64 {
                        edge.push(LifecycleFrame::new(pusher * 1_000 + id, &counts));
                    }
                })
            })
            .collect();
        let closer = {
            let edge = edge.clone();
            thread::spawn(move || edge.close_edge())
        };
        for pusher in pushers {
            pusher.join().unwrap();
        }
        assert!(closer.join().unwrap());
        let delivered = held.kept.lock().unwrap().len();
        let (executed, finalized, failed, recycled, dropped) = counts.snapshot();
        assert_eq!((executed, finalized, failed, recycled), (0, 0, 0, 0));
        assert_eq!(
            delivered + dropped,
            150,
            "every frame is delivered or dropped plainly"
        );
        assert_eq!(held.completions.load(Ordering::SeqCst), 1);
        drop(edge);
        drop(held);
        counts.assert_plainly_dropped(150);
    }
}

#[test]
fn a_closed_edge_refuses_a_new_downstream() {
    let edge = edge(&registry());
    assert!(edge.close_edge());

    let told = Arc::new(Told::default());
    edge.add_downstream(told.clone());
    assert_eq!(
        told.completions.load(Ordering::SeqCst),
        1,
        "a receiver of a closed edge is told it is complete"
    );

    let counts = Arc::new(LifecycleCounts::default());
    edge.push(LifecycleFrame::new(1, &counts));
    assert_eq!(told.pushed.load(Ordering::SeqCst), 0);
    counts.assert_plainly_dropped(1);
    edge.close_edge();
    assert_eq!(told.completions.load(Ordering::SeqCst), 1, "told once");
}

#[test]
fn a_receiver_refused_by_a_closed_edge_that_has_one_is_completed_once() {
    let registry = registry();
    let edge = edge(&registry);
    let first = Arc::new(Told::default());
    edge.add_downstream(first.clone());
    assert!(edge.close_edge());
    assert_eq!(first.completions.load(Ordering::SeqCst), 1);

    let late = Arc::new(Told::default());
    edge.add_downstream(late.clone());
    assert_eq!(
        late.completions.load(Ordering::SeqCst),
        1,
        "a late receiver of a closed edge hears it completed, though the edge refused it"
    );
    let refused = TestReceiver::new();
    edge.add_downstream(refused.clone());
    assert!(refused.is_completed());
    assert!(refused.errors().is_empty());
    assert_eq!(first.completions.load(Ordering::SeqCst), 1);
}

#[test]
fn a_second_downstream_is_refused_or_attached_below() {
    let registry = registry();
    let top = edge(&registry);
    let below = edge(&registry);
    top.add_downstream_node(below.clone());
    let told = Arc::new(Told::default());
    top.add_downstream(told.clone());
    top.push(frame(1));
    assert_eq!(
        told.pushed.load(Ordering::SeqCst),
        1,
        "attached at the bottom"
    );

    let second = TestReceiver::new();
    top.add_downstream(second.clone());
    assert_eq!(second.errors().len(), 1, "a branch ends in one receiver");
}

#[test]
fn attaches_racing_a_close_tell_the_receiver_exactly_once() {
    for _ in 0..ROUNDS {
        let edge = edge(&registry());
        let told = Arc::new(Told::default());
        let barrier = Arc::new(std::sync::Barrier::new(2));
        let attacher = {
            let (edge, told, barrier) = (edge.clone(), told.clone(), barrier.clone());
            thread::spawn(move || {
                barrier.wait();
                edge.add_downstream(told);
            })
        };
        barrier.wait();
        edge.close_edge();
        attacher.join().unwrap();
        assert_eq!(
            told.completions.load(Ordering::SeqCst),
            1,
            "a receiver of a closed edge is told once, whichever came first"
        );
    }
}

#[test]
fn racing_attaches_install_one_downstream_and_refuse_the_rest() {
    for _ in 0..ROUNDS / 10 {
        let edge = edge(&registry());
        let receivers: Vec<_> = (0..4).map(|_| TestReceiver::new()).collect();
        let attachers: Vec<_> = receivers
            .iter()
            .map(|receiver| {
                let (edge, receiver) = (edge.clone(), receiver.clone());
                thread::spawn(move || edge.add_downstream(receiver))
            })
            .collect();
        for attacher in attachers {
            attacher.join().unwrap();
        }
        edge.push(frame(1));
        let delivered = receivers
            .iter()
            .filter(|r| !r.received().is_empty())
            .count();
        let refused = receivers.iter().filter(|r| !r.errors().is_empty()).count();
        assert_eq!((delivered, refused), (1, 3));
    }
}

#[test]
fn set_parent_replaces_the_parent_a_worker_reads_at_its_next_read() {
    let registry = registry();
    let child = edge(&registry);
    let first: Arc<dyn LatticeNode> = edge(&registry);
    let second: Arc<dyn LatticeNode> = edge(&registry);
    child.set_parent(Some(&first));
    // The worker's view holds the first parent until it drains.
    registry.register_reader();
    assert!(Arc::ptr_eq(&child.parent().unwrap(), &first));
    for _ in 0..10 {
        child.set_parent(Some(&first));
    }
    child.set_parent(Some(&second));
    assert!(Arc::ptr_eq(&child.parent().unwrap(), &second));
    child.set_parent(None);
    assert!(child.parent().is_none());
    registry.remove_reader();
}

#[test]
fn pushes_and_set_parent_race_without_a_lock() {
    let registry = registry();
    let child = edge(&registry);
    let told = Arc::new(Told::default());
    child.add_downstream(told.clone());
    let parents: Vec<Arc<dyn LatticeNode>> = (0..4).map(|_| edge(&registry) as _).collect();
    let stop = Arc::new(AtomicBool::new(false));
    let readers: Vec<_> = (0..3)
        .map(|_| {
            let (child, stop) = (child.clone(), stop.clone());
            thread::spawn(move || {
                let mut seen = 0_u64;
                while !stop.load(Ordering::Acquire) {
                    if let Some(parent) = child.parent() {
                        assert!(!parent.is_closed());
                        seen += 1;
                    }
                    child.push(frame(1));
                }
                seen
            })
        })
        .collect();
    for round in 0..ROUNDS {
        child.set_parent(Some(&parents[round % 4]));
    }
    stop.store(true, Ordering::Release);
    for reader in readers {
        reader.join().unwrap();
    }
    assert!(child.parent().is_some());
}
