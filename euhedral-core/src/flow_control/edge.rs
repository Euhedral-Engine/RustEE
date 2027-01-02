use super::edge_flag::EdgeFlag;
use super::edge_slot::EdgeSlot;
use super::registry::UpstreamRegistry;
use super::upstream_queue::UpstreamHandle;
use super::vertex::LatticeVertex;
use super::vertex_operations::RoutingReservation;
use super::views::{Cell, View};
use crate::control_plane::ControlPlaneCache;
use crate::frames::{Failure, FrameBox};
use crate::generics::LatticeReceiver;
use crate::utils::spin_wait;
use euhedral_data_structures::sync::LifecycleMutex;
use std::any::Any;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Weak};

/// Work to run once a retiring edge can no longer receive frames.
pub type Retirement = Box<dyn FnOnce() + Send>;

/// A stage of a lattice: frames flow down through it toward receivers, and demand flows up
/// through it toward the upstream handles.
///
/// Every node is built on a [`LatticeEdge`], which links it to its parent and its downstream.
pub trait LatticeNode: Send + Sync {
    /// The edge this node is built on.
    fn edge(&self) -> &LatticeEdge;

    /// Sends `frame` on toward the receivers, or drops it plainly if it cannot be sent on.
    fn push(&self, frame: FrameBox);

    /// Passes `error` on toward the receivers.
    fn on_error(&self, error: Failure);

    /// Closes the node for good.
    fn close(&self);

    fn is_closed(&self) -> bool;

    /// Called through `child`'s [`defer_retirement`](LatticeEdge::defer_retirement): runs
    /// `action` once `child` can no longer receive frames from this node. The default asks this
    /// node's own parent, as that parent's child.
    fn defer_child_retirement(&self, child: &LatticeEdge, action: Retirement) {
        let _ = child;
        self.edge().defer_retirement(action);
    }

    /// Internal fast-dispatch hook returning an erased `Arc` of a built-in node type.
    /// External implementations inherit the default `None` and dispatch through `dyn LatticeNode`.
    #[doc(hidden)]
    fn fast_node_erased(&self) -> Option<Box<dyn Any>> {
        None
    }
}

/// Concrete dispatch handle for a downstream [`LatticeNode`], populated once at wiring time.
#[derive(Clone)]
pub(crate) enum FastNode {
    Vertex(Arc<LatticeVertex>),
    Edge(Arc<LatticeEdge>),
    Cache(Arc<ControlPlaneCache>),
    Custom(Arc<dyn LatticeNode>),
}

impl FastNode {
    /// Resolves `node` into a concrete built-in variant when possible, falling back to `Custom`.
    pub(crate) fn from_node(node: Arc<dyn LatticeNode>) -> Self {
        if let Some(erased) = node.fast_node_erased() {
            let erased = match erased.downcast::<Arc<LatticeVertex>>() {
                Ok(vertex) => return Self::Vertex(*vertex),
                Err(erased) => erased,
            };
            let erased = match erased.downcast::<Arc<LatticeEdge>>() {
                Ok(edge) => return Self::Edge(*edge),
                Err(erased) => erased,
            };
            if let Ok(cache) = erased.downcast::<Arc<ControlPlaneCache>>() {
                return Self::Cache(*cache);
            }
        }
        Self::Custom(node)
    }
}

/// Where an edge sends its frames.
pub(crate) enum Downstream {
    Receiver(Arc<dyn LatticeReceiver>),
    Vertex(Arc<LatticeVertex>),
    Edge(Arc<LatticeEdge>),
    Cache(Arc<ControlPlaneCache>),
    CustomNode(Arc<dyn LatticeNode>),
}

impl Downstream {
    fn receiver(&self) -> Option<&dyn LatticeReceiver> {
        match self {
            Self::Receiver(receiver) => Some(receiver.as_ref()),
            _ => None,
        }
    }

    fn from_node(node: Arc<dyn LatticeNode>) -> Self {
        match FastNode::from_node(node) {
            FastNode::Vertex(vertex) => Self::Vertex(vertex),
            FastNode::Edge(edge) => Self::Edge(edge),
            FastNode::Cache(cache) => Self::Cache(cache),
            FastNode::Custom(node) => Self::CustomNode(node),
        }
    }

    fn into_node(self) -> Arc<dyn LatticeNode> {
        match self {
            Self::Vertex(vertex) => vertex,
            Self::Edge(edge) => edge,
            Self::Cache(cache) => cache,
            Self::CustomNode(node) => node,
            Self::Receiver(_) => unreachable!("the value handed back is the node set"),
        }
    }

    fn node_edge(&self) -> Option<&LatticeEdge> {
        match self {
            Self::Vertex(vertex) => Some(vertex.edge()),
            Self::Edge(edge) => Some(edge),
            Self::Cache(cache) => Some(cache.edge()),
            Self::CustomNode(node) => Some(node.edge()),
            Self::Receiver(_) => None,
        }
    }
}

/// An edge's parent as the registry's cell holds it: a weak reference to the node above, so a child never keeps
/// its parent alive. [`LatticeEdge::parent`] upgrades it and returns `None` once the parent has dropped.
pub(crate) struct ParentRef(Weak<dyn LatticeNode>);

/// The link every lattice node is built on, and the plain node that only links.
///
/// An edge has at most one downstream: a receiver, which is the floor of the edge's branch, or
/// another node, which extends the branch. Frames pushed into the edge go to the downstream. The
/// downstream is set once, by a compare-and-set (Java's `DOWNSTREAM`), and stays until the edge drops: an edge
/// closes for good, so nothing attaches again, and a push that read it just before the close may still be using it.
///
/// An edge may have a parent, the node above it. Demand from a request or pull climbs from parent
/// to parent, skipped by any closed or draining edge on the way, and the topmost edge serves it
/// from the calling thread's [`UpstreamQueue`](super::UpstreamQueue). Upstream handles are added
/// to the [`UpstreamRegistry`] all linked edges share, through any of them. The parent is a weak reference in a cell
/// of the registry (Java's `PARENT`): a worker reads it from its own view, which a change reaches through a queue.
pub struct LatticeEdge {
    registry: Arc<UpstreamRegistry>,
    drain: Arc<AtomicBool>,
    /// The node built on this edge, handed to children as their parent.
    node: Weak<dyn LatticeNode>,
    /// Weak self-reference for standalone edges created via [`LatticeEdge::new`], used by
    /// concrete internal dispatch.
    self_edge: Weak<LatticeEdge>,
    parent: Cell<ParentRef>,
    routing_owner: LifecycleMutex<RoutingOwner>,
    downstream: EdgeSlot<Downstream>,
    closed: EdgeFlag,
    /// Whether the receiver below was told the edge completed: the closing thread and an attach that finds the
    /// edge closed both try, and the first to take the flag tells.
    told: EdgeFlag,
}

enum RoutingOwner {
    Unowned,
    Owned(Weak<()>),
    Retired,
}

impl LatticeEdge {
    /// A plain edge in `registry`, ignoring demand while `drain` is set.
    pub fn new(registry: &Arc<UpstreamRegistry>, drain: Arc<AtomicBool>) -> Arc<Self> {
        Arc::new_cyclic(|this: &Weak<Self>| {
            let mut edge = Self::for_node(registry, drain, this.clone());
            edge.self_edge = this.clone();
            edge
        })
    }

    /// The edge of the node `node` will point to once constructed.
    pub fn for_node(
        registry: &Arc<UpstreamRegistry>,
        drain: Arc<AtomicBool>,
        node: Weak<dyn LatticeNode>,
    ) -> Self {
        Self {
            registry: registry.clone(),
            drain,
            node,
            self_edge: Weak::new(),
            parent: registry.cell(),
            routing_owner: LifecycleMutex::new(RoutingOwner::Unowned),
            downstream: EdgeSlot::new(),
            closed: EdgeFlag::new(),
            told: EdgeFlag::new(),
        }
    }

    /// Installs `downstream` unless one is installed already, in which case it is handed back
    /// after the winning installation finishes publishing. Sequentially consistent, as Java's
    /// `compareAndSet` is: [`close_edge`](Self::close_edge) pairs with it.
    fn install_downstream(&self, downstream: Downstream) -> Result<(), Downstream> {
        self.await_installation(self.downstream.try_install(downstream))
    }

    fn await_installation<T>(&self, outcome: Result<T, Downstream>) -> Result<T, Downstream> {
        if outcome.is_err() {
            spin_wait::await_while(|| self.downstream.installing());
        }
        outcome
    }

    /// The downstream, if one is installed (Java's `getAcquire`). It lives as long as the edge:
    /// nothing replaces or frees it before the edge drops.
    #[inline]
    fn downstream(&self) -> Option<&Downstream> {
        self.downstream.get().0
    }

    pub fn registry(&self) -> &Arc<UpstreamRegistry> {
        &self.registry
    }

    /// The flag that, while set, makes the edge ignore demand and hold back new upstream handles.
    pub fn drain_flag(&self) -> &Arc<AtomicBool> {
        &self.drain
    }

    /// Java's `drain.getOpaque()`: a hint that decides whether to start a request or a pull; the flag's writer
    /// publishes nothing through it.
    fn is_draining(&self) -> bool {
        self.drain.load(Ordering::Relaxed)
    }

    /// Whether [`close_edge`](Self::close_edge) has run.
    pub fn is_edge_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    /// Java's `CLOSED.getOpaque` on the request and pull path: a hint that decides whether to start.
    fn closed_hint(&self) -> bool {
        self.closed.load(Ordering::Relaxed)
    }

    /// The node above this edge, if it is still alive. Lifecycle code reads the cell under its lock: it is not on the
    /// frame path, and it should not become a reader (a reader's mailbox collects every change of the lattice).
    pub fn parent(&self) -> Option<Arc<dyn LatticeNode>> {
        self.registry.cell_value(&self.parent)?.0.upgrade()
    }

    pub(super) fn reserve_routing_owner(&self, requester: &Weak<()>) -> RoutingReservation {
        let mut owner = self.routing_owner.lock();
        match &*owner {
            RoutingOwner::Owned(existing) if existing.ptr_eq(requester) => {
                RoutingReservation::Existing
            }
            RoutingOwner::Owned(existing) if existing.strong_count() != 0 => {
                RoutingReservation::Refused
            }
            RoutingOwner::Retired => RoutingReservation::Refused,
            RoutingOwner::Unowned | RoutingOwner::Owned(_) => {
                *owner = RoutingOwner::Owned(requester.clone());
                RoutingReservation::Acquired
            }
        }
    }

    pub(super) fn release_routing_owner(&self, requester: &Weak<()>) {
        let mut owner = self.routing_owner.lock();
        debug_assert!(
            matches!(&*owner, RoutingOwner::Owned(existing) if existing.ptr_eq(requester))
        );
        *owner = RoutingOwner::Unowned;
    }

    pub(super) fn retire_routing_owner(&self, requester: &Weak<()>) {
        let mut owner = self.routing_owner.lock();
        debug_assert!(
            matches!(&*owner, RoutingOwner::Owned(existing) if existing.ptr_eq(requester))
        );
        *owner = RoutingOwner::Retired;
    }

    /// Makes `parent` the node above this edge, or detaches the edge with `None`. The edge holds its
    /// parent weakly. The caller must keep parent links acyclic.
    ///
    /// # Panics
    ///
    /// Panics if `parent` belongs to another registry or uses this edge.
    pub fn set_parent(&self, parent: Option<&Arc<dyn LatticeNode>>) {
        if let Some(parent) = parent {
            let parent_edge = parent.edge();
            assert!(
                !std::ptr::eq(self, parent_edge),
                "an edge cannot be its own parent"
            );
            assert!(
                Arc::ptr_eq(&self.registry, &parent_edge.registry),
                "linked edges must share one upstream registry"
            );
        }
        let current = self.registry.cell_value(&self.parent);
        let unchanged = match (&current, parent) {
            (None, None) => true,
            (Some(current), Some(parent)) => {
                current.0.as_ptr().cast::<()>() == Arc::as_ptr(parent).cast::<()>()
            }
            _ => false,
        };
        if !unchanged {
            self.registry.set_cell(
                &self.parent,
                parent.map(|parent| Arc::new(ParentRef(Arc::downgrade(parent)))),
            );
        }
    }

    /// The topmost edge a request or pull from this one reaches: `Some(None)` when this edge is the top,
    /// `Some(Some(node))` for the topmost node above it, and `None` when a closed or draining edge on the way
    /// stops it. One read of the worker's view covers the whole climb.
    fn climb(&self) -> Option<Option<Arc<dyn LatticeNode>>> {
        self.registry.with_view(|view| {
            let mut top: Option<Arc<dyn LatticeNode>> = None;
            let mut next = view.get(&self.parent).and_then(|p| p.0.upgrade());
            while let Some(node) = next {
                let edge = node.edge();
                if edge.closed_hint() || edge.is_draining() {
                    return None;
                }
                next = view.get(&edge.parent).and_then(|p| p.0.upgrade());
                top = Some(node);
            }
            Some(top)
        })
    }

    /// Signals demand for `demand` frames to the upstream handles, through the parents.
    pub fn request(&self, demand: u64) {
        if demand == 0 || self.closed_hint() || self.is_draining() {
            return;
        }
        if self.climb().is_some() {
            self.registry
                .with_thread_queue(|queue| queue.request(demand));
        }
    }

    /// Takes up to `demand` frames from the upstream handles straight into `consumer`, through the
    /// parents, and returns how many. See [`UpstreamQueue::pull`](super::UpstreamQueue::pull).
    pub fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.closed_hint() || self.is_draining() || self.climb().is_none() {
            return 0;
        }
        self.registry
            .with_thread_queue(|queue| queue.pull(consumer, stop, demand))
            .unwrap_or(0)
    }

    /// Adds `handle` to the registry, after waiting for any drain to end.
    pub fn add_upstream_handle(&self, handle: Arc<dyn UpstreamHandle>) {
        spin_wait::await_while(|| self.is_draining());
        self.registry.add_handle(handle);
    }

    /// Makes `receiver` the floor of this edge's branch: the downstream of this edge, or of the
    /// lowest node below it. If the branch already has a receiver, `receiver` is told of the error
    /// instead. A receiver added to an edge that has closed is told it completed, once, whether the edge took it or
    /// refused it.
    pub fn add_downstream(&self, receiver: Arc<dyn LatticeReceiver>) {
        let (outcome, _, _, _) = self.downstream.attach_and_notify(
            &self.closed,
            &self.told,
            Downstream::Receiver(receiver),
            Downstream::receiver,
            LatticeReceiver::on_complete,
        );
        let receiver = match self.await_installation(outcome) {
            Ok(()) => return,
            Err(Downstream::Receiver(receiver)) => receiver,
            Err(_) => unreachable!("the value handed back is the receiver set"),
        };
        match self.downstream().and_then(Downstream::node_edge) {
            Some(edge) => edge.add_downstream(receiver),
            // A refused receiver of a closed edge hears the edge completed, once: it was never installed, so
            // nothing else tells it.
            None if self.closed.load(Ordering::SeqCst) => {
                receiver.on_complete();
            }
            None => receiver.on_error(already_attached()),
        }
    }

    /// Extends this edge's branch with `node`: it becomes the downstream of this edge, or of the
    /// lowest node below it, and that edge becomes its parent. If the branch already ends in a
    /// receiver, `node` is told of the error instead. The caller must keep downstream links acyclic.
    ///
    /// # Panics
    ///
    /// Panics if `node` belongs to another registry or uses the edge where it would attach.
    pub fn add_downstream_node(&self, node: Arc<dyn LatticeNode>) {
        let node_edge = node.edge();
        assert!(
            !std::ptr::eq(self, node_edge),
            "an edge cannot be its own downstream"
        );
        assert!(
            Arc::ptr_eq(&self.registry, &node_edge.registry),
            "linked edges must share one upstream registry"
        );
        let node = match self.install_downstream(Downstream::from_node(node)) {
            Ok(()) => {
                if let Some(edge) = self.downstream().and_then(Downstream::node_edge) {
                    let parent = self.node.upgrade().expect("a live node owns its edge");
                    edge.set_parent(Some(&parent));
                }
                return;
            }
            Err(rejected) => rejected.into_node(),
        };
        match self.downstream().and_then(Downstream::node_edge) {
            Some(below) => below.add_downstream_node(node),
            None => node.on_error(already_attached()),
        }
    }

    /// Sends `frame` to the downstream, or drops it plainly if there is none or the edge has closed.
    #[inline]
    pub fn push_downstream(&self, frame: FrameBox) {
        let mut edge = self;
        loop {
            match edge.live_downstream() {
                Some(Downstream::Receiver(receiver)) => {
                    receiver.push(frame);
                    return;
                }
                Some(Downstream::Vertex(vertex)) => {
                    vertex.push(frame);
                    return;
                }
                Some(Downstream::Edge(next)) => edge = next,
                Some(Downstream::Cache(cache)) => {
                    cache.push_direct(frame);
                    return;
                }
                Some(Downstream::CustomNode(node)) => {
                    node.push(frame);
                    return;
                }
                None => return,
            }
        }
    }

    /// Sends `frame` to the downstream using an already-borrowed `view` of the shared registry,
    /// or drops it plainly if there is none or the edge has closed.
    #[inline(always)]
    pub(crate) fn push_in_view(&self, view: &View<'_>, frame: FrameBox) {
        self.downstream
            .send(&self.closed, frame, |downstream, frame| match downstream {
                Downstream::Vertex(vertex) => vertex.push_in_view(view, frame),
                Downstream::Cache(cache) => cache.push_direct(frame),
                Downstream::Receiver(receiver) => receiver.push(frame),
                Downstream::CustomNode(node) => node.push(frame),
                Downstream::Edge(next) => LatticeVertex::push_edge_in_view_loop(view, next, frame),
            });
    }

    /// Passes `error` to the downstream, if any.
    pub fn error_downstream(&self, error: Failure) {
        match self.live_downstream() {
            Some(Downstream::Receiver(receiver)) => receiver.on_error(error),
            Some(Downstream::Vertex(vertex)) => vertex.on_error(error),
            Some(Downstream::Edge(edge)) => edge.error_downstream(error),
            Some(Downstream::Cache(cache)) => cache.on_error(error),
            Some(Downstream::CustomNode(node)) => node.on_error(error),
            None => {}
        }
    }

    /// The downstream, unless the edge has closed: a relaxed read of the flag (Java's opaque one) and an acquire
    /// load of the slot. No reference count: the slot's value lives as long as the edge.
    #[inline]
    pub(crate) fn live_downstream(&self) -> Option<&Downstream> {
        self.downstream.live(&self.closed).0
    }

    /// Closes the edge for good: pushes stop reaching its downstream, and a receiver is told it is complete.
    /// Returns whether this call closed it.
    pub fn close_edge(&self) -> bool {
        self.downstream
            .close_and_notify(
                &self.closed,
                &self.told,
                Downstream::receiver,
                LatticeReceiver::on_complete,
            )
            .0
    }

    /// Runs `action` once this edge can no longer receive frames from its parent: right away
    /// without a parent, otherwise when the parent says so.
    pub fn defer_retirement(&self, action: Retirement) {
        match self.parent() {
            Some(parent) => parent.defer_child_retirement(self, action),
            None => action(),
        }
    }
}

impl LatticeNode for LatticeEdge {
    fn edge(&self) -> &LatticeEdge {
        self
    }

    fn push(&self, frame: FrameBox) {
        self.push_downstream(frame);
    }

    fn on_error(&self, error: Failure) {
        self.error_downstream(error);
    }

    fn close(&self) {
        self.close_edge();
    }

    fn is_closed(&self) -> bool {
        self.is_edge_closed()
    }

    #[doc(hidden)]
    fn fast_node_erased(&self) -> Option<Box<dyn Any>> {
        self.self_edge
            .upgrade()
            .map(|edge| Box::new(edge) as Box<dyn Any>)
    }
}

fn already_attached() -> Failure {
    "the branch already ends in a receiver".into()
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/edge.rs"]
mod tests;
