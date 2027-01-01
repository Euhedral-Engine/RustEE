//! Routing vertices, and the interceptor that feeds sources into them.
//!
//! A vertex publishes its routing table as a [`RoutingState`], one generation at a time, as Java's `LatticeVertex`
//! publishes its `routingState`. The generation lives in a cell of the lattice's registry (see
//! [`Cell`]): a remap builds the next one under the rebalance lock and sends it, through a queue,
//! to every worker, which applies it to its own view at the start of its next cycle or read. A push reads its
//! worker's view: no atomic and no reference count, where Java's reader count (`admission`) is a compare-and-set up
//! and a decrement down on a line every pusher shares.
//!
//! Java's collector keeps a retired state alive for the readers that loaded its pointer just before the swap. Here
//! the readers hold an `Arc`: the last holder of a generation to let go of it, the store or a worker's view, drops
//! it, and the drop releases the downstreams no later generation routes to.

use super::edge::{Downstream, FastNode, LatticeEdge, LatticeNode, Retirement};
use super::identity::IdentityAllocator;
use super::placement::{Placement, SetBeforeStart};
use super::registry::UpstreamRegistry;
use super::upstream_queue::{Claim, ClaimKey, UpstreamHandle, note_routed_push};
use super::vertex_operations::{
    RetirementGate, RouteIndex, accepted_mapping, apply_valid_mapping, attach_if_open,
    await_attachment, close_then, dispatch_route, forward_placed_frame, materialize_routes,
    prefers_core_origin, prefers_socket_origin, reserve_routing, route_hash_index, route_nonempty,
    select_route,
};
use super::vertex_registration::Registration;
use super::views::Cell;
use super::views::View;
use crate::control_plane::locality_allows;
use crate::frames::{Failure, FrameBox};
use crate::generics::{LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell};
use crate::ingest::{QueueSource, SingleUseSource};
use crate::utils::discard_panic_payload;
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::{HotScope, LifecycleMutex};
use euhedral_hardware_utils::util::CpuSet;
use std::any::Any;
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;
use std::io;
use std::panic::{self, AssertUnwindSafe};
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, Weak};
use std::thread;

/// Picks the active downstream for a frame: an index below `state.len()` into
/// [`RoutingState::mappings`].
pub type RoutingFunction = Arc<dyn Fn(&FrameBox, &RoutingState) -> usize + Send + Sync>;

/// How a vertex selects an active downstream index for a frame.
pub enum Router {
    /// Routes by the frame's routing hash.
    ByHash,
    /// Routes to the origin's socket when active and required by the policy, otherwise by hash.
    Socket,
    /// Routes to the origin's core when active and required by the policy, otherwise by rotated hash.
    ShardCore,
    /// Routes using a caller-supplied [`RoutingFunction`].
    Custom(RoutingFunction),
}

/// The default routing: spreads frames over `map_size` slots by their routing hash, so frames with
/// the same routing hash take the same slot.
#[inline]
pub fn route_by_hash(frame: &FrameBox, map_size: usize) -> usize {
    route_hash_index(frame.header().routing_hash(), map_size)
}

/// Returned when a closed vertex is asked to take on an upstream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LatticeClosed;

impl fmt::Display for LatticeClosed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the vertex is closed")
    }
}

impl Error for LatticeClosed {}

/// Why a vertex could not ingest an upstream source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IngestError {
    /// The vertex is closed.
    Closed,
    /// The source attached a different source to the interceptor during registration.
    SourceRefused,
}

impl From<LatticeClosed> for IngestError {
    fn from(_: LatticeClosed) -> Self {
        Self::Closed
    }
}

impl fmt::Display for IngestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Closed => f.write_str("the vertex is closed"),
            Self::SourceRefused => {
                f.write_str("the source attached a different upstream during registration")
            }
        }
    }
}

impl Error for IngestError {}

/// Identifies a downstream node by the address of its edge.
fn key(edge: &LatticeEdge) -> usize {
    edge as *const LatticeEdge as usize
}

/// What a generation holds: the routing table and the downstreams it routes to.
#[derive(Default)]
struct Table {
    mappings: Vec<usize>,
    active_indexes: Vec<Option<usize>>,
    handles: Vec<Option<Arc<dyn LatticeNode>>>,
    /// Dense array of active downstream dispatch handles indexed directly by routing index
    /// (`0..mappings.len()`), matching `mappings` order without double-indexing or `Option`.
    active_fast: Box<[FastNode]>,
}

impl Table {
    fn empty(downstream_count: usize) -> Self {
        Self {
            mappings: Vec::new(),
            active_indexes: vec![None; downstream_count],
            handles: vec![None; downstream_count],
            active_fast: Box::new([]),
        }
    }

    /// Each active downstream once, however many ids map to it.
    fn unique_handles(&self) -> impl Iterator<Item = &Arc<dyn LatticeNode>> {
        let mut seen = HashSet::with_capacity(self.mappings.len());
        self.mappings.iter().filter_map(move |&id| {
            let handle = self.handles[id].as_ref()?;
            seen.insert(key(handle.edge())).then_some(handle)
        })
    }
}

/// One generation of a vertex's routing table: which downstreams are active, in what order.
///
/// A generation is immutable. Remapping publishes a new one, and a push routes with the generation in its worker's
/// view. A downstream that a remap drops is closed once the last holder of every generation that routes to it has let
/// go.
pub struct RoutingState {
    table: Table,
    _routing_owner: Option<Arc<()>>,
    vertex: Weak<LatticeVertex>,
}

impl RoutingState {
    fn table(&self) -> &Table {
        &self.table
    }

    /// The number of active downstreams.
    pub fn len(&self) -> usize {
        self.table.mappings.len()
    }

    pub fn is_empty(&self) -> bool {
        self.table.mappings.is_empty()
    }

    /// The ids of the active downstreams, in ascending order: a routing index selects one.
    pub fn mappings(&self) -> &[usize] {
        &self.table.mappings
    }

    /// The routing index of downstream `downstream_id`, or `None` if it is inactive.
    pub fn active_index(&self, downstream_id: usize) -> Option<usize> {
        self.table
            .active_indexes
            .get(downstream_id)
            .copied()
            .flatten()
    }

    /// Downstream `downstream_id`, if it is active.
    pub fn downstream(&self, downstream_id: usize) -> Option<&Arc<dyn LatticeNode>> {
        self.table.handles.get(downstream_id)?.as_ref()
    }
}

impl Drop for RoutingState {
    /// The last holder of a generation lets go of it: Java's `releaseHandlesWhenQuiescent`, run by whoever drops last.
    fn drop(&mut self) {
        let table = std::mem::take(&mut self.table);
        match self.vertex.upgrade() {
            Some(vertex) => vertex.release_generation(table),
            None => drop(table),
        }
    }
}

/// A downstream some generation still routes to.
struct Reference {
    generations: usize,
    retirements: Vec<Retirement>,
}

/// The rebalance state, under the vertex's lifecycle lock (Java's `routingUpdateLock`).
struct Book {
    references: HashMap<usize, Reference>,
    retirement: RetirementGate,
    close_retirements: Vec<Retirement>,
}

/// Hot routing state shared between [`LatticeVertex`] and its [`UpstreamInterceptor`]s.
///
/// Holds no strong reference to [`LatticeVertex`], [`UpstreamRegistry`], or
/// [`UpstreamInterceptor`], so dropping a vertex never leaks (`RoutingState` holds only a
/// `Weak<LatticeVertex>`).
struct RoutingCore {
    closed: AtomicBool,
    /// Java's `routingState`: the published generation, a cell of the registry that each worker
    /// reads from its view.
    routing: Cell<RoutingState>,
    /// Whether the placement has a policy of its own. A plain flag, written with the policy before
    /// the lattice starts (see [`LatticeVertex::set_placement_policy`]): while it is false a push
    /// and a pull do nothing placement-related, and cost this one load.
    custom: SetBeforeStart<bool>,
    /// The placement policy that runs on every frame before the routing function, if this vertex
    /// has a placement. Its policy is always there: until one is set it places nothing, and
    /// `custom` is false.
    placement: Option<Arc<Placement>>,
    router: Router,
}

impl RoutingCore {
    /// Picks the active downstream for `frame` in `view`, assuming the caller already checked
    /// that this vertex is open.
    #[inline(always)]
    fn select_in_state<'v>(
        &self,
        view: &'v View<'_>,
        state: &'v RoutingState,
        frame: &mut FrameBox,
        place: bool,
    ) -> RouteIndex<'v> {
        // The very first thing a routed frame meets: the placement policy, if one was set. Whether
        // the policy placed the frame changes nothing here: the routing honours whatever origin
        // the frame has.
        if place
            && *self.custom.get()
            && let Some(placement) = &self.placement
        {
            placement.apply_in(view, frame);
        }
        let header = frame.header();
        let indexes = &state.table().active_indexes;
        match &self.router {
            Router::ByHash => RouteIndex::Hash(header.routing_hash()),
            Router::Socket => RouteIndex::Socket(
                indexes,
                prefers_socket_origin(header.routing_policy()).then(|| header.packed_origin()),
                header.routing_hash(),
            ),
            Router::ShardCore => RouteIndex::Core(
                indexes,
                prefers_core_origin(header.routing_policy()).then(|| header.packed_origin()),
                header.routing_hash(),
            ),
            Router::Custom(route) => {
                let index = route(frame, state);
                assert!(
                    index < state.len(),
                    "the routing function chose index {index} of {} active downstreams",
                    state.len()
                );
                RouteIndex::Custom(index)
            }
        }
    }

    /// Picks the active downstream for `frame` in `view`, returning `None` if this vertex is
    /// closed or has no active downstreams.
    #[inline(always)]
    fn route_one<'v>(
        &self,
        view: &'v View<'_>,
        frame: &mut FrameBox,
        place: bool,
    ) -> Option<&'v FastNode> {
        if self.closed.load(Ordering::Acquire) {
            return None;
        }
        let state = view.get(&self.routing)?;
        let slots = &state.table().active_fast;
        if slots.is_empty() {
            return None;
        }
        select_route(slots, self.select_in_state(view, state, frame, place))
    }

    /// Routes `frame`, running the placement policy first if `place` and the vertex has a policy
    /// set. A frame the policy has placed already (an interceptor's pull did) is routed with `place`
    /// false.
    #[inline]
    fn route_frame(
        &self,
        registry: &Arc<UpstreamRegistry>,
        frame: FrameBox,
        place: bool,
    ) -> Result<(), FrameBox> {
        let _hot = HotScope::enter();
        if self.closed.load(Ordering::Acquire) {
            return Err(frame);
        }
        registry.with_view(move |view| {
            let Some(state) = view.get(&self.routing) else {
                return Err(frame);
            };
            let slots: &[FastNode] = &state.table().active_fast;
            route_nonempty(slots.len(), frame, |mut frame| {
                let route = self.select_in_state(view, state, &mut frame, place);
                dispatch_route(Some((slots, route)), frame, |node, frame| match node {
                    FastNode::Vertex(shard) => shard.push_in_view(view, frame),
                    FastNode::Edge(edge) => edge.push_in_view(view, frame),
                    FastNode::Cache(cache) => cache.push_direct(frame),
                    FastNode::Custom(node) => node.push(frame),
                })
            })
        })
    }
}

/// A node that routes each frame to exactly one of a fixed number of downstream nodes.
///
/// The downstreams are numbered `0..downstream_count`; a [mapping](Self::set_downstream_mapping)
/// makes some of them active, and the [routing function](RoutingFunction) picks among the active
/// ones. The default routes by hash, so frames with the same routing hash stay together while the
/// mapping holds. Mapping, closing and retirement all wait for pushes in flight on the previous
/// generation: see [`RoutingState`].
///
/// Sources join the vertex through [`ingest`](Self::ingest), which wraps each in an
/// [`UpstreamInterceptor`].
pub struct LatticeVertex {
    edge: LatticeEdge,
    name: String,
    downstream_count: usize,
    routing_owner: Arc<()>,
    core: Arc<RoutingCore>,
    /// Java's `routingUpdateLock` and the state it guards.
    book: LifecycleMutex<Book>,
    upstream_sequence: AtomicU64,
    this: Weak<LatticeVertex>,
}

impl LatticeVertex {
    /// A vertex in `registry` with `downstream_count` downstream slots, routing by hash. `name`
    /// is the log target.
    pub fn new(
        registry: &Arc<UpstreamRegistry>,
        name: impl Into<String>,
        downstream_count: usize,
    ) -> Arc<Self> {
        Self::build(registry, name, downstream_count, Router::ByHash, None)
    }

    /// Like [`new`](Self::new), routing with `route`.
    pub fn with_routing(
        registry: &Arc<UpstreamRegistry>,
        name: impl Into<String>,
        downstream_count: usize,
        route: impl Fn(&FrameBox, &RoutingState) -> usize + Send + Sync + 'static,
    ) -> Arc<Self> {
        Self::build(
            registry,
            name,
            downstream_count,
            Router::Custom(Arc::new(route)),
            None,
        )
    }

    /// Like [`with_routing`](Self::with_routing), running `placement`'s policy on each frame before `route` sees it.
    pub fn with_placement(
        registry: &Arc<UpstreamRegistry>,
        name: impl Into<String>,
        downstream_count: usize,
        placement: Arc<Placement>,
        route: impl Fn(&FrameBox, &RoutingState) -> usize + Send + Sync + 'static,
    ) -> Arc<Self> {
        Self::build(
            registry,
            name,
            downstream_count,
            Router::Custom(Arc::new(route)),
            Some(placement),
        )
    }

    /// Sets the placement policy of a vertex made with [`with_placement`](Self::with_placement); returns whether it has
    /// a placement. See
    /// [`ControlPlaneLattice::set_placement_policy`](crate::control_plane::ControlPlaneLattice::set_placement_policy).
    ///
    /// # Safety
    ///
    /// The caller must have exclusive access to the policy and the placement flag during replacement, with no
    /// outstanding shared references. Every later read must synchronize with the replacement. Set the policy
    /// before ingesting any source.
    pub unsafe fn set_placement_policy(
        &self,
        policy: impl Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static,
    ) -> bool {
        let Some(placement) = &self.core.placement else {
            return false;
        };
        // SAFETY: the caller has exclusive access to the policy and flag during replacement.
        unsafe {
            placement.set_policy(policy);
            self.core.custom.set(true);
        }
        true
    }

    /// Like [`with_routing`](Self::with_routing), using a built-in concrete [`Router`].
    pub fn with_router(
        registry: &Arc<UpstreamRegistry>,
        name: impl Into<String>,
        downstream_count: usize,
        router: Router,
        placement: Option<Arc<Placement>>,
    ) -> Arc<Self> {
        Self::build(registry, name, downstream_count, router, placement)
    }

    fn build(
        registry: &Arc<UpstreamRegistry>,
        name: impl Into<String>,
        downstream_count: usize,
        router: Router,
        placement: Option<Arc<Placement>>,
    ) -> Arc<Self> {
        let name = name.into();
        let routing = registry.cell::<RoutingState>();
        let core = Arc::new(RoutingCore {
            closed: AtomicBool::new(false),
            routing,
            custom: SetBeforeStart::new(false),
            placement,
            router,
        });
        let vertex = Arc::new_cyclic(|this: &Weak<Self>| Self {
            edge: LatticeEdge::for_node(registry, Arc::new(AtomicBool::new(false)), this.clone()),
            name,
            downstream_count,
            routing_owner: Arc::new(()),
            core,
            book: LifecycleMutex::new(Book {
                references: HashMap::new(),
                retirement: RetirementGate::new(),
                close_retirements: Vec::new(),
            }),
            upstream_sequence: AtomicU64::new(0),
            this: this.clone(),
        });
        vertex.publish(Table::empty(downstream_count));
        vertex
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn downstream_count(&self) -> usize {
        self.downstream_count
    }

    /// Sets or clears the drain flag. While it is set, demand is ignored, new upstreams wait, and
    /// the mapping may change.
    pub fn set_drain(&self, drain: bool) {
        self.edge.drain_flag().store(drain, Ordering::SeqCst);
    }

    /// Java's `drain.getOpaque()` in `serviceable`.
    #[inline]
    fn is_draining(&self) -> bool {
        self.edge.drain_flag().load(Ordering::Relaxed)
    }

    /// Runs `f` on the current routing generation as the calling thread sees it: a worker's view as of its last drain.
    pub fn with_routing_state<R>(&self, f: impl FnOnce(&RoutingState) -> R) -> R {
        self.edge.registry().with_view(|view| {
            let state = view
                .get(&self.core.routing)
                .expect("a vertex has a routing generation from its construction until it drops");
            f(state)
        })
    }

    /// The routing index of downstream `downstream_id` in the current generation.
    pub fn active_downstream_index(&self, downstream_id: usize) -> Option<usize> {
        self.with_routing_state(|state| state.active_index(downstream_id))
    }

    /// Downstream `downstream_id`, if it is active in the current generation.
    pub fn downstream(&self, downstream_id: usize) -> Option<Arc<dyn LatticeNode>> {
        self.with_routing_state(|state| state.downstream(downstream_id).cloned())
    }

    /// Runs `f` on the published generation, unless the vertex is closed. Java's `acquireRoutingState`, with the
    /// worker's view in the place of the count: one acquire load of the closed flag and a read of the view.
    #[inline]
    fn with_route<R>(&self, f: impl FnOnce(&View<'_>, &RoutingState) -> R) -> Option<R> {
        if self.core.closed.load(Ordering::Acquire) {
            return None;
        }
        self.edge
            .registry()
            .with_view(|view| view.get(&self.core.routing).map(|state| f(view, state)))
    }

    /// Publishes a new routing generation in which the downstreams with ids in `active` are
    /// active, `handles[id]` being downstream `id`. The vertex becomes their parent. Downstreams
    /// the new generation drops are closed once the generations routing to them are released.
    ///
    /// Returns false, changing nothing, unless the vertex is draining and open, every active id is
    /// below [`downstream_count`](Self::downstream_count), and every active id has a handle.
    /// An edge must be fresh or reserved by this vertex's live routing generations.
    /// A successful reservation returns true even if a concurrent close prevents publication.
    /// The caller must stop pushes for the drain to mean anything: setting the flag does not
    /// wait for pushes in flight.
    ///
    /// # Panics
    ///
    /// Panics if an active handle belongs to another registry or links the vertex to itself.
    pub fn set_downstream_mapping(
        &self,
        active: &[usize],
        handles: &[Option<Arc<dyn LatticeNode>>],
    ) -> bool {
        let mut mappings = active.to_vec();
        mappings.sort_unstable();
        mappings.dedup();
        let valid = mappings
            .iter()
            .all(|&id| id < self.downstream_count && handles.get(id).is_some_and(Option::is_some));
        if !valid {
            return false;
        }
        apply_valid_mapping(
            mappings,
            |mappings| {
                for &id in mappings {
                    let handle = handles[id].as_ref().expect("validated above");
                    let edge = handle.edge();
                    if !Arc::ptr_eq(self.edge.registry(), edge.registry()) {
                        return Err("linked edges must share one upstream registry");
                    }
                    if ptr::eq(&self.edge, edge) {
                        return Err("a lattice edge cannot be linked to itself");
                    }
                }
                Ok(())
            },
            |mappings| self.install_mapping(mappings, handles),
        )
        .unwrap_or_else(|error| panic!("{error}"))
    }

    fn install_mapping(
        &self,
        mappings: Vec<usize>,
        handles: &[Option<Arc<dyn LatticeNode>>],
    ) -> bool {
        let this: Arc<dyn LatticeNode> = self.this.upgrade().expect("a live vertex is shared");
        let mut table = Table::empty(self.downstream_count);
        let active_fast = materialize_routes(
            &mappings,
            &mut table.active_indexes,
            &mut table.handles,
            |id| {
                let handle = handles[id].clone().expect("validated above");
                let fast = FastNode::from_node(handle.clone());
                (handle, fast)
            },
        );
        table.active_fast = active_fast.into_boxed_slice();
        table.mappings = mappings;

        {
            let owner = Arc::downgrade(&self.routing_owner);
            let edges: Vec<_> = table.unique_handles().map(|handle| handle.edge()).collect();
            let mut book = self.book.lock();
            if !self.edge.drain_flag().load(Ordering::Acquire) || self.is_closed() {
                return false;
            }
            if !reserve_routing(
                &edges,
                |edge| edge.reserve_routing_owner(&owner),
                |edge| edge.release_routing_owner(&owner),
            ) {
                return false;
            }
            for edge in edges {
                book.references
                    .entry(key(edge))
                    .or_insert_with(|| Reference {
                        generations: 0,
                        retirements: Vec::new(),
                    })
                    .generations += 1;
            }
        }

        let next = self.generation(table);
        for handle in next.table.unique_handles() {
            handle.edge().set_parent(Some(&this));
        }
        accepted_mapping(|| {
            self.edge.registry().set_cell_if(
                &self.core.routing,
                |_| !self.core.closed.load(Ordering::SeqCst),
                Some(next),
            )
        })
    }

    fn generation(&self, table: Table) -> Arc<RoutingState> {
        let routing_owner = (!table.mappings.is_empty()).then(|| self.routing_owner.clone());
        Arc::new(RoutingState {
            table,
            _routing_owner: routing_owner,
            vertex: self.this.clone(),
        })
    }

    /// Sends a generation with `table` to every worker, and lets go of the one it replaces. Java retires the old state
    /// first and publishes second, so a reader that finds the retired state waits for the writer between the two;
    /// here the new one is published first and no reader waits.
    fn publish(&self, table: Table) {
        let next = self.generation(table);
        self.edge
            .registry()
            .set_cell(&self.core.routing, Some(next));
    }

    /// Java's `releaseHandlesWhenQuiescent`: a generation has no holder left. Closes the downstreams no other
    /// generation routes to and runs their retirements, then, once the vertex is closed and nothing routes anywhere,
    /// the close retirements. Rebalance work, run once per generation by whichever thread let go of it last.
    fn release_generation(&self, table: Table) {
        let _cold = HotScope::leave();
        let mut closing = Vec::new();
        let mut retirements = Vec::new();
        {
            let refs: Vec<_> = table
                .unique_handles()
                .map(|handle| (handle, handle.edge()))
                .collect();
            let owner = Arc::downgrade(&self.routing_owner);
            let mut book = self.book.lock();
            for (handle, edge) in refs {
                let key = key(edge);
                let reference = book
                    .references
                    .get_mut(&key)
                    .expect("registered generation");
                reference.generations -= 1;
                if reference.generations == 0 {
                    edge.retire_routing_owner(&owner);
                    let reference = book.references.remove(&key).expect("present above");
                    closing.push(handle.clone());
                    retirements.extend(reference.retirements);
                }
            }
            if !closing.is_empty() {
                book.retirement.start_close();
            }
        }
        // The generation's handles go with it, outside the lock.
        drop(table);
        let close_retirements = close_then(
            &closing,
            |handle| {
                if let Err(payload) = panic::catch_unwind(AssertUnwindSafe(|| handle.close())) {
                    discard_panic_payload(payload);
                    log::error!(target: &self.name, "failed to close a retired downstream");
                }
            },
            || {
                let mut book = self.book.lock();
                if !closing.is_empty() {
                    book.retirement.finish_close();
                }
                let no_routes = book.references.is_empty();
                if book.retirement.release_waiters(self.is_closed(), no_routes) {
                    std::mem::take(&mut book.close_retirements)
                } else {
                    Vec::new()
                }
            },
        );
        drop(closing);
        let deferred: Vec<Retirement> = retirements.into_iter().chain(close_retirements).collect();
        if deferred.is_empty() {
            return;
        }
        if UpstreamRegistry::in_reader_context() {
            // The last holder is a reader letting go (a worker, a producer, or any thread on a frame path): a retirement
            // may close a clone and wait for its workers, which for this very worker is waiting for itself, and for any
            // other stalls its frames. Java runs it here, on the last reader of the retired state; here it goes to a
            // thread of its own. The writer's own drop of a replaced generation, on a lifecycle thread, runs it inline.
            hand_off(&self.name, deferred);
        } else {
            for action in deferred {
                run_retirement(&self.name, action);
            }
        }
    }

    fn run_retirement(&self, action: Retirement) {
        run_retirement(&self.name, action);
    }

    /// Closes the vertex to routing, then runs `after_routes_retire` once every generation has
    /// been released and every downstream closed while this vertex is live. Dropping the last
    /// vertex owner hands off pending callbacks without waiting for held generations.
    pub fn close_after_routes_retire(&self, after_routes_retire: impl FnOnce() + Send + 'static) {
        let after_routes_retire: Retirement = Box::new(after_routes_retire);
        {
            let mut book = self.book.lock();
            if self.core.closed.load(Ordering::Acquire) {
                if !book.retirement.ready() {
                    book.close_retirements.push(after_routes_retire);
                    return;
                }
                drop(book);
                self.run_retirement(after_routes_retire);
                return;
            }
            self.core.closed.store(true, Ordering::SeqCst);
            book.close_retirements.push(after_routes_retire);
        }
        self.publish(Table::empty(self.downstream_count));
        self.edge.close_edge();
    }

    /// Routes `frame` to one active downstream, or hands it back if none is active.
    ///
    /// # Panics
    ///
    /// Panics if the routing function returns an index outside the active downstreams.
    #[inline]
    pub fn try_push(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.core.route_frame(self.edge.registry(), frame, true)
    }

    /// Routes `frame` through an already-borrowed `view` of the shared registry, unrolling the
    /// standard two-vertex control plane (`global -> shard -> edge -> cache/receiver`) without
    /// recursion.
    #[inline(always)]
    pub(crate) fn push_in_view(&self, view: &View<'_>, frame: FrameBox) {
        Self::dispatch_second_vertex(view, self, frame);
    }

    /// Second unrolled hop (`shard -> edge -> cache/receiver`), falling back to an iterative loop
    /// only for graphs deeper than two vertices.
    #[inline(always)]
    fn dispatch_second_vertex<'v>(
        view: &'v View<'_>,
        shard: &'v LatticeVertex,
        mut frame: FrameBox,
    ) {
        let Some(second) = shard.core.route_one(view, &mut frame, true) else {
            return;
        };
        match second {
            FastNode::Edge(edge) => Self::deliver_via_edge(view, edge, frame),
            FastNode::Cache(cache) => cache.push_direct(frame),
            FastNode::Custom(node) => node.push(frame),
            FastNode::Vertex(next) => Self::push_in_view_loop(view, next, frame),
        }
    }

    /// Delivers `frame` through a leaf `LatticeEdge` directly to its `Cache`, `Receiver`, or
    /// `CustomNode`, falling back to the iterative loop for chained edges or deeper vertices.
    #[inline(always)]
    fn deliver_via_edge<'v>(view: &'v View<'_>, edge: &'v LatticeEdge, frame: FrameBox) {
        match edge.live_downstream() {
            Some(Downstream::Cache(cache)) => cache.push_direct(frame),
            Some(Downstream::Receiver(receiver)) => receiver.push(frame),
            Some(Downstream::CustomNode(node)) => node.push(frame),
            Some(Downstream::Vertex(vertex)) => Self::push_in_view_loop(view, vertex, frame),
            Some(Downstream::Edge(next)) => Self::push_edge_in_view_loop(view, next, frame),
            None => {}
        }
    }

    /// Iterative traversal for graphs deeper than the unrolled two-vertex fast path.
    #[cold]
    #[inline(never)]
    fn push_in_view_loop<'v>(
        view: &'v View<'_>,
        mut vertex: &'v LatticeVertex,
        mut frame: FrameBox,
    ) {
        loop {
            let Some(next) = vertex.core.route_one(view, &mut frame, true) else {
                return;
            };
            match next {
                FastNode::Vertex(v) => vertex = v,
                FastNode::Edge(e) => {
                    let mut edge: &'v LatticeEdge = e;
                    loop {
                        match edge.live_downstream() {
                            Some(Downstream::Vertex(v)) => {
                                vertex = v;
                                break;
                            }
                            Some(Downstream::Edge(next_edge)) => edge = next_edge,
                            Some(Downstream::Cache(cache)) => {
                                cache.push_direct(frame);
                                return;
                            }
                            Some(Downstream::Receiver(receiver)) => {
                                receiver.push(frame);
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
                FastNode::Cache(cache) => {
                    cache.push_direct(frame);
                    return;
                }
                FastNode::Custom(node) => {
                    node.push(frame);
                    return;
                }
            }
        }
    }

    /// Iterative traversal starting from a chained `LatticeEdge`.
    #[cold]
    #[inline(never)]
    pub(crate) fn push_edge_in_view_loop<'v>(
        view: &'v View<'_>,
        mut edge: &'v LatticeEdge,
        frame: FrameBox,
    ) {
        loop {
            match edge.live_downstream() {
                Some(Downstream::Edge(next)) => edge = next,
                Some(Downstream::Vertex(vertex)) => {
                    Self::push_in_view_loop(view, vertex, frame);
                    return;
                }
                Some(Downstream::Cache(cache)) => {
                    cache.push_direct(frame);
                    return;
                }
                Some(Downstream::Receiver(receiver)) => {
                    receiver.push(frame);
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

    /// Wraps `source` in an [`UpstreamInterceptor`] that feeds this vertex, and adds it to the
    /// registry. A closed vertex completes `source` and returns [`IngestError::Closed`]. If
    /// `source`'s [`add_downstream`](LatticeSource::add_downstream) attaches a different source to
    /// the interceptor, both the mismatched source and the interceptor are completed and
    /// [`IngestError::SourceRefused`] is returned.
    pub fn ingest(
        &self,
        source: Arc<dyn LatticeSource>,
    ) -> Result<Arc<UpstreamInterceptor>, IngestError> {
        if self.is_closed() {
            source.complete();
            return Err(IngestError::Closed);
        }
        let interceptor = UpstreamInterceptor::new(self);
        source.clone().add_downstream(interceptor.clone());
        if !interceptor.attach(source) {
            interceptor.complete();
            return Err(IngestError::SourceRefused);
        }
        if interceptor.is_complete() && self.is_closed() {
            return Err(IngestError::Closed);
        }
        Ok(interceptor)
    }

    /// Places this vertex below `upstream`, at the bottom of its branch.
    pub fn add_upstream_node(&self, upstream: &dyn LatticeNode) -> Result<(), LatticeClosed> {
        if self.is_closed() {
            return Err(LatticeClosed);
        }
        let this = self.this.upgrade().expect("a live vertex is shared");
        upstream.edge().add_downstream_node(this);
        Ok(())
    }
}

impl Drop for LatticeVertex {
    fn drop(&mut self) {
        self.core.closed.store(true, Ordering::SeqCst);
        // The retirements still waiting for a generation to be released will never be released by one: the release of a
        // generation upgrades this vertex's `Weak`, which does not upgrade now. No frame can route through a dropped
        // vertex, so what was waiting for the routes to retire has nothing left to wait for. Run them on a thread of
        // their own: one of them can be the close of a clone that no one else will close.
        let pending: Vec<Retirement> = {
            let book = self.book.get_mut();
            let mut pending: Vec<Retirement> = book
                .references
                .values_mut()
                .flat_map(|reference| std::mem::take(&mut reference.retirements))
                .collect();
            pending.append(&mut book.close_retirements);
            pending
        };
        // The registry holds the generation, and the generation holds the downstreams: let go of it with the vertex.
        // This can be the last hold on a generation, on a frame-path thread that held the last upgraded `Weak`, but it
        // runs no retirement itself, for the same reason.
        self.edge.registry().set_cell(&self.core.routing, None);
        if !pending.is_empty() {
            hand_off(&self.name, pending);
        }
    }
}

impl LatticeNode for LatticeVertex {
    fn edge(&self) -> &LatticeEdge {
        &self.edge
    }

    /// Routes `frame`, or drops it plainly if no downstream is active.
    fn push(&self, frame: FrameBox) {
        let _ = self.try_push(frame);
    }

    /// Passes `error` to every active downstream once.
    fn on_error(&self, error: Failure) {
        let _ = self.with_route(|_, state| {
            let targets: Vec<_> = state.table().unique_handles().collect();
            match targets.as_slice() {
                [] => {}
                [only] => only.on_error(error),
                _ => {
                    let shared: Arc<dyn Error + Send + Sync> = Arc::from(error.into_boxed_error());
                    for target in targets {
                        target.on_error(Failure::from(SharedFailure(shared.clone())));
                    }
                }
            }
        });
    }

    fn close(&self) {
        self.close_after_routes_retire(|| {});
    }

    fn is_closed(&self) -> bool {
        self.core.closed.load(Ordering::Acquire)
    }

    /// Runs `action` once no generation routes to `child`: at once if none does now.
    fn defer_child_retirement(&self, child: &LatticeEdge, action: Retirement) {
        let action = {
            let mut book = self.book.lock();
            match book.references.get_mut(&key(child)) {
                Some(reference) => {
                    reference.retirements.push(action);
                    return;
                }
                None => action,
            }
        };
        self.run_retirement(action);
    }

    #[doc(hidden)]
    fn fast_node_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|vertex| Box::new(vertex) as Box<dyn Any>)
    }
}

fn run_retirement(name: &str, action: Retirement) {
    if let Err(payload) = panic::catch_unwind(AssertUnwindSafe(action)) {
        discard_panic_payload(payload);
        log::error!(target: name, "failed to retire a downstream owner");
    }
}

/// Runs `deferred` on a thread of its own; never falls back to running inline on the calling
/// thread.
fn hand_off(name: &str, deferred: Vec<Retirement>) {
    hand_off_with(name, deferred, |thread_name, task| {
        thread::Builder::new()
            .name(thread_name)
            .spawn(task)
            .map(|_| ())
    });
}

fn hand_off_with(
    name: &str,
    deferred: Vec<Retirement>,
    spawn: impl FnOnce(String, Box<dyn FnOnce() + Send>) -> io::Result<()>,
) {
    let thread_name = format!("{name}-retire");
    let log_name = name.to_owned();
    let task: Box<dyn FnOnce() + Send> = Box::new(move || {
        for action in deferred {
            run_retirement(&log_name, action);
        }
    });
    if let Err(error) = spawn(thread_name.clone(), task) {
        if thread::panicking() {
            log::error!(
                target: name,
                "failed to spawn retirement thread {thread_name} while unwinding: {error}"
            );
        } else {
            panic!("failed to spawn retirement thread {thread_name}: {error}");
        }
    }
}

/// A token for the calling thread: nonzero, and different from every other thread's.
#[inline]
fn thread_token() -> u64 {
    static NEXT: IdentityAllocator = IdentityAllocator::new();
    thread_local! {
        static TOKEN: u64 = NEXT.allocate();
    }
    TOKEN.with(|token| *token)
}

/// One error handed to several downstreams.
#[derive(Debug)]
struct SharedFailure(Arc<dyn Error + Send + Sync>);

impl fmt::Display for SharedFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl Error for SharedFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        self.0.source()
    }
}

/// An action [`LatticeReceiver::serialize`] hands to the interceptor.
type Action = Box<dyn FnOnce() + Send>;

/// Concrete dispatch handle for an upstream [`LatticeSource`], resolved once at attach time.
enum FastSource {
    Queue(Arc<QueueSource>),
    SingleUse(Arc<SingleUseSource>),
    Custom(Arc<dyn LatticeSource>),
}

impl FastSource {
    fn from_source(source: Arc<dyn LatticeSource>) -> Self {
        if let Some(erased) = source.fast_source_erased() {
            let erased = match erased.downcast::<Arc<QueueSource>>() {
                Ok(queue) => return Self::Queue(*queue),
                Err(erased) => erased,
            };
            if let Ok(single) = erased.downcast::<Arc<SingleUseSource>>() {
                return Self::SingleUse(*single);
            }
        }
        Self::Custom(source)
    }

    #[inline]
    fn pull<C, S>(&self, consumer: &mut C, stop: &mut S, demand: u64) -> u64
    where
        C: FnMut(FrameBox),
        S: FnMut(&FrameBox) -> bool,
    {
        match self {
            Self::Queue(queue) => queue.pull_generic(consumer, stop, demand),
            Self::SingleUse(single) => single.pull_generic(consumer, stop, demand),
            Self::Custom(source) => source.pull(consumer, stop, demand),
        }
    }

    #[inline]
    fn request(&self, demand: u64) {
        match self {
            Self::Queue(queue) => queue.request_direct(demand),
            Self::SingleUse(single) => single.request_direct(demand),
            Self::Custom(source) => source.request(demand),
        }
    }

    fn complete(&self) {
        match self {
            Self::Queue(queue) => queue.complete(),
            Self::SingleUse(single) => single.complete(),
            Self::Custom(source) => source.complete(),
        }
    }
}

/// The source an interceptor feeds from: installed once, taken once.
///
/// Installing is a compare-and-set from empty, so it needs no claim: it is done before the
/// interceptor is registered, as the source is announced to the interceptor, and a worker that
/// finds the handle finds the source. Reading and taking happen only while the interceptor's claim
/// is held, which orders them against each other.
struct UpstreamSlot {
    source: AtomicPtr<FastSource>,
}

impl UpstreamSlot {
    const fn new() -> Self {
        Self {
            source: AtomicPtr::new(ptr::null_mut()),
        }
    }

    /// Installs `source` if the slot was never filled; returns whether it did.
    fn install(&self, source: FastSource) -> bool {
        let raw = Box::into_raw(Box::new(source));
        let installed = self
            .source
            .compare_exchange(ptr::null_mut(), raw, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok();
        if !installed {
            // SAFETY: `raw` came from `Box::into_raw` above and was not published.
            drop(unsafe { Box::from_raw(raw) });
        }
        installed
    }

    /// The source, if one is installed and not yet taken.
    ///
    /// # Safety
    ///
    /// The caller holds the interceptor's claim, which keeps `take` from running, and does not use
    /// the reference after it releases the claim.
    #[inline]
    unsafe fn get(&self) -> Option<&FastSource> {
        // SAFETY: a non-null pointer was published by `install` from a `Box`, and is freed only by
        // `take` or by the drop of the slot. `take` runs under the claim, which the caller holds for
        // as long as it uses the reference, and the borrow of the slot rules out the drop.
        unsafe { self.source.load(Ordering::Acquire).as_ref() }
    }

    /// Takes the source out of the slot.
    ///
    /// # Safety
    ///
    /// The caller holds the interceptor's claim, which keeps `get` borrows from being alive.
    unsafe fn take(&self) -> Option<FastSource> {
        let raw = self.source.swap(ptr::null_mut(), Ordering::SeqCst);
        // SAFETY: a non-null pointer came from `Box::into_raw` in `install`, and the swap handed
        // its ownership to this call alone.
        (!raw.is_null()).then(|| *unsafe { Box::from_raw(raw) })
    }
}

impl Drop for UpstreamSlot {
    fn drop(&mut self) {
        let raw = *self.source.get_mut();
        if !raw.is_null() {
            // SAFETY: as in `take`; `&mut self` rules out any other access.
            drop(unsafe { Box::from_raw(raw) });
        }
    }
}

/// A source fed into a [`LatticeVertex`], as an [`UpstreamHandle`] workers service.
///
/// Frames the source pushes are routed by the vertex. A worker pulls or requests through the
/// interceptor only while it holds the interceptor's [`Claim`], so the source sees one worker at a
/// time. A panic in the source's pull or request is logged and completes the interceptor.
///
/// # The claim
///
/// The claim is a counter, `wip`. A caller that moves it from zero holds the claim; a caller that
/// finds it non-zero has lost and goes elsewhere. Nothing waits. [`try_acquire`] hands the winner a
/// [`Claim`], which `pull`, `request` and `release` require, so safe code cannot service the source
/// without holding the claim or give the claim back without having it.
///
/// [`try_acquire`]: UpstreamHandle::try_acquire
///
/// # Serialized actions
///
/// [`serialize`](LatticeReceiver::serialize) hands an action to whoever holds the claim, or runs it
/// itself when nobody does. An action never runs while a `pull` or `request` of the source is in
/// progress, runs exactly once, and runs in the order it was handed over.
///
/// The three steps that keep an action from being stranded:
///
/// 1. `serialize` offers the action to a queue, then publishes `pending`, then tries the claim
///    (`fetch_add`).
/// 2. A caller that takes the claim to run an action, and a holder that takes it back, run the
///    queued actions, clearing `pending` with one swap.
/// 3. A holder releases with one swap of `wip` to zero, and only a swap that returns more than 1
///    means a caller tried the claim meanwhile: then it takes the claim back and runs the actions.
///    The argument is on `release_claim`. A release nobody contended is the `fetch_add` and one
///    swap.
///
/// # The source
///
/// The source is installed before the interceptor is registered, and the interceptor lets it go
/// when it finishes, through `serialize`, so a source that holds the interceptor in turn is not
/// kept alive by the pair. The source's identity is a weak reference, whose allocation is not reused
/// while the interceptor lives, so a new source never compares equal to a dropped one.
pub struct UpstreamInterceptor {
    vertex: Weak<LatticeVertex>,
    core: Arc<RoutingCore>,
    registry: Arc<UpstreamRegistry>,
    log_target: String,
    sequence: u64,
    /// Unforgeable key minting and verifying [`Claim`]s taken from this interceptor.
    claim_key: ClaimKey,
    wip: CachePadded<AtomicU64>,
    /// The token of the thread inside a `request` on this interceptor, or zero.
    serving_by: AtomicU64,
    /// Last push outcome observed by the thread inside `request` (0 = none, 1 = unroutable, 2 = routed),
    /// flushed once to thread-local `SERVICING` when `request` exits.
    serving_pushed: AtomicU8,
    pending: AtomicBool,
    actions: Producer<Action, Multi>,
    drain: SourceCell<Consumer<Action, Single>>,
    upstream: UpstreamSlot,
    /// The source taken, for identity only.
    ///
    /// A leaked `Box` installed once by a compare-and-set and freed when the interceptor drops; null until then.
    identity: AtomicPtr<Weak<dyn LatticeSource>>,
    registration: Registration,
    this: Weak<UpstreamInterceptor>,
}

struct RegistrationAbort<'a> {
    interceptor: &'a UpstreamInterceptor,
    armed: bool,
}

impl Drop for RegistrationAbort<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.interceptor.finish_with(|| {
                if let Err(payload) = panic::catch_unwind(AssertUnwindSafe(|| {
                    self.interceptor.let_go_of_the_source(true);
                })) {
                    // A cleanup panic or its payload must not replace the publication panic.
                    std::mem::forget(payload);
                }
            });
        }
    }
}

impl Drop for UpstreamInterceptor {
    fn drop(&mut self) {
        let raw = *self.identity.get_mut();
        if !raw.is_null() {
            // SAFETY: as in `identity`; `&mut self` rules out any reader.
            drop(unsafe { Box::from_raw(raw) });
        }
    }
}

impl UpstreamInterceptor {
    fn new(vertex: &LatticeVertex) -> Arc<Self> {
        let (_, actions_producer, actions_consumer) = MpscQueue::new_with_handles(16);
        Arc::new_cyclic(|this| Self {
            vertex: vertex.this.clone(),
            core: vertex.core.clone(),
            registry: vertex.edge.registry().clone(),
            log_target: vertex.name.clone(),
            sequence: vertex.upstream_sequence.fetch_add(1, Ordering::Relaxed),
            claim_key: ClaimKey::new(),
            wip: CachePadded::new(AtomicU64::new(0)),
            serving_by: AtomicU64::new(0),
            serving_pushed: AtomicU8::new(0),
            pending: AtomicBool::new(false),
            actions: actions_producer,
            drain: SourceCell::new(actions_consumer),
            upstream: UpstreamSlot::new(),
            identity: AtomicPtr::new(ptr::null_mut()),
            registration: Registration::new(),
            this: this.clone(),
        })
    }

    /// Installs the source's identity unless one is installed already, in which case it is handed back.
    fn install_identity(
        &self,
        weak: Weak<dyn LatticeSource>,
    ) -> Result<(), Weak<dyn LatticeSource>> {
        let raw = Box::into_raw(Box::new(weak));
        match self.identity.compare_exchange(
            ptr::null_mut(),
            raw,
            Ordering::SeqCst,
            Ordering::SeqCst,
        ) {
            Ok(_) => Ok(()),
            // SAFETY: `raw` came from `Box::into_raw` just above and was not published.
            Err(_) => Err(*unsafe { Box::from_raw(raw) }),
        }
    }

    /// The identity, if a source was taken: an acquire load. It lives as long as the interceptor.
    fn identity(&self) -> Option<&Weak<dyn LatticeSource>> {
        // SAFETY: a non-null pointer came from `Box::into_raw` in `install_identity`, is never replaced, and is
        // freed only when the interceptor drops, which the borrow of `self` rules out.
        unsafe { self.identity.load(Ordering::Acquire).as_ref() }
    }

    /// Whether `source` is the source this interceptor took. The interceptor lets its source go
    /// when it finishes, and still answers for it.
    pub fn has_upstream(&self, source: &Arc<dyn LatticeSource>) -> bool {
        self.identity().is_some_and(|attached| {
            attached.as_ptr().cast::<()>() == Arc::as_ptr(source).cast::<()>()
        })
    }

    /// Takes `source` as the upstream and adds the interceptor to the registry. Returns `true` if
    /// `source` is the attached upstream (either freshly installed or already attached), and
    /// `false` if a different source was already attached (completing `source` and leaving it out).
    fn attach(&self, source: Arc<dyn LatticeSource>) -> bool {
        let weak = Arc::downgrade(&source);
        if let Err(other) = self.install_identity(weak) {
            let attached = self.identity().expect("set above");
            if !Weak::ptr_eq(attached, &other) {
                log::error!(target: &self.log_target, "an interceptor takes one source");
                source.complete();
                return false;
            }
            return true;
        }
        let this = self.this.upgrade().expect("a live interceptor");
        let handle: Arc<dyn UpstreamHandle> = this;
        // The source is in place before any worker can find the handle.
        let installed = self.upstream.install(FastSource::from_source(source));
        debug_assert!(installed, "the identity admits one source");
        // The interceptor may have finished before the source arrived, with nothing to release.
        // Either the finisher's release sees the source installed above, or this check sees the
        // finish: both sides are sequentially consistent.
        if self.registration.is_complete(Ordering::SeqCst) {
            self.let_go_of_the_source(true);
        }
        let Some(vertex) = self.vertex.upgrade() else {
            self.complete();
            return true;
        };
        crate::utils::spin_wait::await_while(|| {
            await_attachment(
                self.is_complete_direct(),
                vertex.is_closed(),
                vertex.is_draining(),
            )
        });
        let started = attach_if_open(
            vertex.core.closed.load(Ordering::SeqCst),
            || self.complete(),
            || self.register_handle(handle),
        );
        if started && vertex.is_closed() {
            self.complete();
        }
        true
    }

    fn register_handle(&self, handle: Arc<dyn UpstreamHandle>) {
        let _ = self.registration.publish(
            handle,
            |_| self.registry.count_handle(),
            |_| self.registry.remove_handle(),
            |handle| {
                let mut abort = RegistrationAbort {
                    interceptor: self,
                    armed: true,
                };
                self.registry.publish_counted_handle(handle);
                abort.armed = false;
            },
        );
    }

    /// Completes the interceptor and its source, and stops counting it as a live handle.
    pub fn complete(&self) {
        if self.finish() {
            log::trace!(target: &self.log_target, "closing an upstream interceptor");
            self.let_go_of_the_source(true);
        }
    }

    /// Marks the interceptor complete; returns whether this call did.
    fn finish(&self) -> bool {
        self.finish_with(|| {})
    }

    fn finish_with(&self, on_first: impl FnOnce()) -> bool {
        self.registration
            .finish(|_| self.registry.remove_handle(), on_first)
            .0
    }

    /// Drops the source, after completing it if `complete_it`, once no `pull` or `request` of it
    /// is in progress.
    fn let_go_of_the_source(&self, complete_it: bool) {
        let Some(this) = self.this.upgrade() else {
            return;
        };
        self.serialize(Box::new(move || {
            // SAFETY: a serialized action runs under the claim.
            let source = unsafe { this.upstream.take() };
            if complete_it && let Some(source) = &source {
                source.complete();
            }
        }));
    }

    /// The vertex, if a worker may service the source now.
    #[inline]
    fn serviceable(&self, demand: u64) -> Option<Arc<LatticeVertex>> {
        if demand == 0 || self.is_complete() || self.core.closed.load(Ordering::Relaxed) {
            return None;
        }
        self.vertex
            .upgrade()
            .filter(|vertex| !vertex.core.closed.load(Ordering::Relaxed) && !vertex.is_draining())
    }

    /// Checks that `claim` was taken from this interceptor.
    #[inline]
    fn assert_own(&self, claim: &Claim) {
        assert!(
            self.claim_key.owns(claim),
            "a claim is serviced only by the handle it was taken from"
        );
    }

    /// Runs the queued actions. The caller holds the claim.
    fn run_actions(&self) {
        // One swap both reads and clears the flag, so an action offered after it keeps the flag set
        // for the next look.
        if !self.pending.swap(false, Ordering::SeqCst) {
            return;
        }
        // The caller holds the interceptor's claim, so no `pull` or `request` is in progress and
        // the cell's own claim is free.
        let mut drain = self.drain.enter();
        while let Some(action) = drain.poll() {
            if panic::catch_unwind(AssertUnwindSafe(action)).is_err() {
                log::error!(target: &self.log_target, "a serialized action panicked");
            }
        }
    }

    /// Gives the claim back, and runs the actions that arrived while it was held. The caller holds
    /// the claim.
    ///
    /// The release is one swap of `wip` to zero. If it returns 1, no caller tried the claim while it
    /// was held, so no `serialize` is waiting on it: a `serialize` whose `fetch_add` follows the
    /// swap finds zero and runs its own action. If it returns more, some caller's `fetch_add`
    /// preceded the swap, and the swap acquires from it. A `serialize` publishes `pending` before its
    /// `fetch_add`, so the holder now sees `pending` and takes the claim again to run the actions;
    /// a caller that only tried the claim (a worker that lost) leaves `pending` clear and the holder
    /// returns. When the holder cannot take the claim again, whoever holds it received that failed
    /// attempt in its own swap, sees more than 1, and runs the actions.
    #[inline]
    fn release_claim(&self) {
        while self.wip.swap(0, Ordering::AcqRel) != 1 {
            if !self.pending.load(Ordering::SeqCst) || self.wip.fetch_add(1, Ordering::SeqCst) != 0
            {
                return;
            }
            self.run_actions();
        }
    }

    #[inline]
    pub(crate) fn sequence_direct(&self) -> u64 {
        self.sequence
    }

    #[inline]
    pub(crate) fn is_complete_direct(&self) -> bool {
        self.registration.is_complete(Ordering::Acquire)
    }

    #[inline]
    pub(crate) fn try_acquire_direct(&self) -> Option<Claim> {
        (self.wip.fetch_add(1, Ordering::SeqCst) == 0).then(|| self.claim_key.mint())
    }

    #[inline]
    pub(crate) fn release_direct(&self, claim: Claim) {
        assert!(
            self.claim_key.authorize_release(claim),
            "a claim is serviced only by the handle it was taken from"
        );
        self.release_claim();
    }

    /// Concrete monomorphized pull path used by `UpstreamQueue` for built-in interceptors.
    #[inline]
    pub(crate) fn pull_direct<C, S>(
        &self,
        claim: &mut Claim,
        consumer: &mut C,
        stop: &mut S,
        demand: u64,
    ) -> Option<u64>
    where
        C: FnMut(FrameBox),
        S: FnMut(&FrameBox) -> bool,
    {
        self.assert_own(claim);
        let vertex = self.serviceable(demand)?;
        // SAFETY: `claim` proves this caller holds the claim: it is the only one, so no action
        // runs and no other `pull` or `request` is in progress.
        let upstream = unsafe { self.upstream.get() }?;
        let pulled = panic::catch_unwind(AssertUnwindSafe(|| {
            // With a policy of its own set, each frame the source hands over is placed before the fragment's consumer sees it. A
            // frame the policy placed on a core other than the puller's, and kept there (a cache-local or socket-local
            // frame whose origin the puller does not match), goes through the routing, which honours the origin; every
            // other frame reaches the fragment's consumer on the core it is already on. The pull runs inside one read of
            // the routing view, so the CPUs are read once and held with no reference-count traffic for a worker; the
            // wrapper is a closure on this stack. A vertex with no policy set (one plain flag to find out) hands the
            // fragment's consumer straight through: no view is read.
            if *vertex.core.custom.get()
                && let Some(placement) = &vertex.core.placement
            {
                let registry = vertex.edge.registry();
                // Where this worker runs; a thread that did not say routes every frame that was placed.
                let here = registry.worker_location();
                placement.within(registry, |placement| {
                    let mut place_or_route = |mut frame: FrameBox| {
                        let redirect = placement.apply(&mut frame)
                            && !here.is_some_and(|here| locality_allows(&frame, here, None));
                        forward_placed_frame(
                            frame,
                            redirect,
                            |frame| vertex.core.route_frame(registry, frame, false).is_ok(),
                            |routed| note_routed_push(self.claim_key.id(), routed),
                            &mut *consumer,
                        );
                    };
                    upstream.pull(&mut place_or_route, stop, demand)
                })
            } else {
                upstream.pull(consumer, stop, demand)
            }
        }));
        match pulled {
            Ok(pulled) => Some(pulled),
            Err(_) => {
                log::error!(target: &self.log_target, "an upstream panicked during a pull");
                self.complete();
                None
            }
        }
    }

    /// Concrete request path used by `UpstreamQueue` for built-in interceptors.
    #[inline]
    pub(crate) fn request_direct(&self, claim: &mut Claim, demand: u64) {
        self.assert_own(claim);
        let Some(_vertex) = self.serviceable(demand) else {
            return;
        };
        // SAFETY: as in `pull_direct`.
        let Some(upstream) = (unsafe { self.upstream.get() }) else {
            return;
        };
        // Buffer the last push outcome on this thread in `serving_pushed` so TLS `SERVICING` is
        // updated at most once per request instead of once per frame.
        self.serving_pushed.store(0, Ordering::Relaxed);
        self.serving_by.store(thread_token(), Ordering::Relaxed);
        let requested = panic::catch_unwind(AssertUnwindSafe(|| upstream.request(demand)));
        self.serving_by.store(0, Ordering::Relaxed);
        let pushed = self.serving_pushed.load(Ordering::Relaxed);
        if pushed != 0 {
            note_routed_push(self.claim_key.id(), pushed == 2);
        }
        drop(_vertex);
        if requested.is_err() {
            log::error!(target: &self.log_target, "an upstream panicked during a request");
            self.complete();
        }
    }

    /// Concrete push path used by `DownstreamSlot` and `LatticeHotSource` for built-in
    /// interceptors.
    #[inline]
    pub(crate) fn push_direct(&self, frame: FrameBox) {
        let routed = self.core.route_frame(&self.registry, frame, true).is_ok();
        let serving = self.serving_by.load(Ordering::Relaxed);
        if serving != 0 && serving == thread_token() {
            self.serving_pushed
                .store(if routed { 2 } else { 1 }, Ordering::Relaxed);
            return;
        }
        note_routed_push(self.claim_key.id(), routed);
    }
}

impl UpstreamHandle for UpstreamInterceptor {
    #[inline]
    fn sequence(&self) -> u64 {
        self.sequence_direct()
    }

    #[inline]
    fn pull(
        &self,
        claim: &mut Claim,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> Option<u64> {
        self.pull_direct(
            claim,
            &mut |frame| consumer(frame),
            &mut |frame| stop(frame),
            demand,
        )
    }

    #[inline]
    fn request(&self, claim: &mut Claim, demand: u64) {
        self.request_direct(claim, demand);
    }

    #[inline]
    fn is_complete(&self) -> bool {
        self.is_complete_direct()
    }

    #[inline]
    fn try_acquire(&self) -> Option<Claim> {
        self.try_acquire_direct()
    }

    #[inline]
    fn release(&self, claim: Claim) {
        self.release_direct(claim);
    }

    #[doc(hidden)]
    fn fast_handle_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|interceptor| Box::new(interceptor) as Box<dyn Any>)
    }
}

impl LatticeTerminal for UpstreamInterceptor {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        self.attach(upstream);
    }
}

impl LatticeReceiver for UpstreamInterceptor {
    /// Routes `frame` through the vertex, or drops it plainly if it cannot be routed.
    #[inline]
    fn push(&self, frame: FrameBox) {
        self.push_direct(frame);
    }

    fn on_complete(&self) {
        if self.finish() {
            log::trace!(target: &self.log_target, "an upstream completed");
            self.let_go_of_the_source(false);
        }
    }

    fn on_error(&self, error: Failure) {
        if self.finish() {
            log::error!(target: &self.log_target, "an upstream failed: {error}");
            self.let_go_of_the_source(false);
        }
    }

    /// Runs `action` at once if no worker holds the source, otherwise when the holder releases it.
    fn serialize(&self, action: Box<dyn FnOnce() + Send>) {
        if self.actions.offer(action).is_err() {
            unreachable!("the action queue is unbounded");
        }
        self.pending.store(true, Ordering::SeqCst);
        if self.wip.fetch_add(1, Ordering::SeqCst) == 0 {
            self.run_actions();
            self.release_claim();
        }
    }

    #[doc(hidden)]
    fn fast_receiver_erased(&self) -> Option<Box<dyn Any>> {
        self.this
            .upgrade()
            .map(|interceptor| Box::new(interceptor) as Box<dyn Any>)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/vertex.rs"]
mod tests;
