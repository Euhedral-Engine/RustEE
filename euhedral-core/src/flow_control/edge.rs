use super::registry::UpstreamRegistry;
use super::upstream_queue::UpstreamHandle;
use super::vertex::LatticeVertex;
use super::views::{Cell, View};
use crate::control_plane::ControlPlaneCache;
use crate::frames::{Failure, FrameBox, FrameError};
use crate::generics::LatticeReceiver;
use crate::utils::spin_wait;
use std::any::Any;
use std::cell::UnsafeCell;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering, fence};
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

    /// Sends `frame` on toward the receivers. A frame that cannot be sent on is finished with an
    /// error.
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

const DOWNSTREAM_EMPTY: u8 = 0;
const DOWNSTREAM_INSTALLING: u8 = 1;
const DOWNSTREAM_READY: u8 = 2;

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
    /// Publication state for the inline `downstream` slot (`EMPTY` -> `INSTALLING` -> `READY`).
    downstream_state: AtomicU8,
    /// Inline downstream installed once by `install_downstream` and dropped when the edge drops.
    downstream: UnsafeCell<MaybeUninit<Downstream>>,
    closed: AtomicBool,
    /// Whether the receiver below was told the edge completed: the closing thread and an attach that finds the
    /// edge closed both try, and the first to take the flag tells.
    told: AtomicBool,
}

// SAFETY: `downstream` is written once by the single thread that transitions `downstream_state`
// from `DOWNSTREAM_EMPTY` to `DOWNSTREAM_INSTALLING`, published via a `SeqCst` store of
// `DOWNSTREAM_READY`, and thereafter only read through shared references after an `Acquire` load
// observes `DOWNSTREAM_READY`. `Downstream` is `Send + Sync`.
unsafe impl Sync for LatticeEdge {}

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
            downstream_state: AtomicU8::new(DOWNSTREAM_EMPTY),
            downstream: UnsafeCell::new(MaybeUninit::uninit()),
            closed: AtomicBool::new(false),
            told: AtomicBool::new(false),
        }
    }

    /// Installs `downstream` unless one is installed already, in which case it is handed back
    /// after the winning installation finishes publishing. Sequentially consistent, as Java's
    /// `compareAndSet` is: [`close_edge`](Self::close_edge) pairs with it.
    fn install_downstream(&self, downstream: Downstream) -> Result<(), Downstream> {
        match self.downstream_state.compare_exchange(
            DOWNSTREAM_EMPTY,
            DOWNSTREAM_INSTALLING,
            Ordering::Acquire,
            Ordering::Acquire,
        ) {
            Ok(_) => {
                // SAFETY: winning `EMPTY -> INSTALLING` grants exclusive write access to
                // `downstream`; no reader accesses it until `DOWNSTREAM_READY` is stored below.
                unsafe {
                    (*self.downstream.get()).write(downstream);
                }
                self.downstream_state
                    .store(DOWNSTREAM_READY, Ordering::SeqCst);
                Ok(())
            }
            Err(_) => {
                spin_wait::await_while(|| {
                    self.downstream_state.load(Ordering::Acquire) == DOWNSTREAM_INSTALLING
                });
                Err(downstream)
            }
        }
    }

    /// The downstream, if one is installed (Java's `getAcquire`). It lives as long as the edge:
    /// nothing replaces or frees it before the edge drops.
    #[inline]
    fn downstream(&self) -> Option<&Downstream> {
        if self.downstream_state.load(Ordering::Acquire) == DOWNSTREAM_READY {
            // SAFETY: `DOWNSTREAM_READY` is stored with `SeqCst` (Release) only after
            // `downstream` is initialized, and nothing mutates it again before `Drop`, which the
            // borrow of `self` rules out.
            Some(unsafe { (*self.downstream.get()).assume_init_ref() })
        } else {
            None
        }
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

    /// Makes `parent` the node above this edge, or detaches the edge with `None`. The edge holds its
    /// parent weakly.
    ///
    /// # Panics
    ///
    /// Panics if `parent` belongs to another registry.
    pub fn set_parent(&self, parent: Option<&Arc<dyn LatticeNode>>) {
        if let Some(parent) = parent {
            assert!(
                Arc::ptr_eq(&self.registry, &parent.edge().registry),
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
        let receiver = match self.install_downstream(Downstream::Receiver(receiver)) {
            Ok(()) => {
                // The close may have run before the receiver was installed and found nobody to tell.
                if self.closed.load(Ordering::SeqCst) {
                    self.tell_complete();
                }
                return;
            }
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
    /// receiver, `node` is told of the error instead.
    ///
    /// # Panics
    ///
    /// Panics if `node` belongs to another registry.
    pub fn add_downstream_node(&self, node: Arc<dyn LatticeNode>) {
        assert!(
            Arc::ptr_eq(&self.registry, &node.edge().registry),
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

    /// Sends `frame` to the downstream, or finishes it with an error if there is none or the edge has closed.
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
                None => {
                    fail_no_downstream(frame);
                    return;
                }
            }
        }
    }

    /// Sends `frame` to the downstream using an already-borrowed `view` of the shared registry,
    /// or finishes it with an error if there is none or the edge has closed.
    #[inline(always)]
    pub(crate) fn push_in_view(&self, view: &View<'_>, frame: FrameBox) {
        match self.live_downstream() {
            Some(Downstream::Vertex(vertex)) => vertex.push_in_view(view, frame),
            Some(Downstream::Cache(cache)) => cache.push_direct(frame),
            Some(Downstream::Receiver(receiver)) => receiver.push(frame),
            Some(Downstream::CustomNode(node)) => node.push(frame),
            Some(Downstream::Edge(next)) => {
                LatticeVertex::push_edge_in_view_loop(view, next, frame)
            }
            None => fail_no_downstream(frame),
        }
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
        if self.closed.load(Ordering::Relaxed) {
            return None;
        }
        self.downstream()
    }

    /// Tells the receiver below, if any, that the edge completed, unless something did already.
    fn tell_complete(&self) {
        if let Some(Downstream::Receiver(receiver)) = self.downstream()
            && !self.told.swap(true, Ordering::SeqCst)
        {
            receiver.on_complete();
        }
    }

    /// Closes the edge for good: pushes stop reaching its downstream, and a receiver is told it is complete.
    /// Returns whether this call closed it.
    pub fn close_edge(&self) -> bool {
        if self.closed.swap(true, Ordering::SeqCst) {
            return false;
        }
        // Pairs with the attach that sets the downstream and then reads the flag: either that attach sees the edge
        // closed, or this read of the downstream sees the attach.
        fence(Ordering::SeqCst);
        self.tell_complete();
        true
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

impl Drop for LatticeEdge {
    fn drop(&mut self) {
        if *self.downstream_state.get_mut() == DOWNSTREAM_READY {
            // SAFETY: `&mut self` rules out any concurrent access, and `DOWNSTREAM_READY` proves
            // `downstream` was initialized and not yet dropped.
            unsafe {
                self.downstream.get_mut().assume_init_drop();
            }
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

/// Error returned when a frame reaches an edge or node with no downstream attached.
pub fn no_downstream() -> FrameError {
    FrameError::failed("the edge has no downstream")
}

/// Finishes `frame` through [`FrameBox::do_finally_with_error`] with [`no_downstream`].
#[cold]
#[inline(never)]
pub fn fail_no_downstream(frame: FrameBox) {
    frame.do_finally_with_error(no_downstream());
}

fn already_attached() -> Failure {
    "the branch already ends in a receiver".into()
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/edge.rs"]
mod tests;
