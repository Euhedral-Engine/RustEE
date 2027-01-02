//! Guard flow-control mounts and the native adapters that call verified operations.

use super::Source;
use super::rules::{
    unconditional_item_start, unconditional_module_item, unique_item_body, unique_item_start,
};
use super::tokens::{Token, tokens};

const MODULE: &str = "euhedral-core/src/flow_control/mod.rs";
const RECEIVER: &str = "euhedral-core/src/flow_control/hot_receiver.rs";
const SCHEDULE: &str = "euhedral-core/src/flow_control/upstream_queue/schedule.rs";
const HOT_SLOT: &str = "euhedral-core/src/flow_control/hot_source/slot.rs";
const IDENTITY: &str = "euhedral-core/src/flow_control/base/identity.rs";
const PLACEMENT: &str = "euhedral-core/src/flow_control/placement.rs";
const VIEW_EPOCH: &str = "euhedral-core/src/flow_control/views/epoch.rs";
const VIEW_STORAGE: &str = "euhedral-core/src/flow_control/views/storage.rs";
const EDGE_SLOT: &str = "euhedral-core/src/flow_control/edge/slot.rs";
const EDGE_TEARDOWN: &str = "euhedral-core/src/flow_control/edge/slot/teardown.rs";
const EDGE_TEARDOWN_SHA: &str = "1889eeb65e6f8f622d709ae963595e48f1b1cafd92ec784249e74d8e5eb19d88";
const NATIVE_EDGE_SLOT: &[&str] = &[r#"#[path = "slot/teardown.rs"] mod teardown;"#];
const VERTEX_OPERATIONS: &str = "euhedral-core/src/flow_control/vertex/operations.rs";
const NATIVE_HOT_SLOT: &[&str] = &[
    "use super::word::{Refusal, State, classify};",
    "use crate::frames::box_owner::BoxOwner;",
    "impl<T> Default for Slot<T> {
        fn default() -> Self { Self::new() }
    }",
];
const NATIVE_IDENTITY: &[&str] = &["impl<Label> IdentityAllocator<Label> {
    pub(super) fn allocate(&self) -> u64 {
        self.try_allocate().expect(\"flow control identities exhausted\")
    }
}"];
const NATIVE_PLACEMENT: &[&str] = &[
    r##"use super::registry::UpstreamRegistry;"##,
    r##"use super::views::{Cell, View}"##,
    r##"use crate::frames::FrameBox;"##,
    r##"use euhedral_hardware_utils::util::CpuSet;"##,
    r##"use std::sync::Arc;"##,
    r##"use std::sync::LazyLock;"##,
    r##"pub type PlacementPolicy = dyn Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static;"##,
    r##"static NO_CPUS: LazyLock<CpuSet> = LazyLock::new(CpuSet::new);"##,
    r##"fn no_placement(_frame: &mut FrameBox, _cpus: &CpuSet) -> bool {
    false
}"##,
    r##"unsafe impl<T: Send + Sync> Sync for SetBeforeStart<T> {}"##,
    r##"pub struct Placement {
    /// Written only by [`set_policy`](Self::set_policy), while nothing reads it.
    policy: SetBeforeStart<Box<PlacementPolicy>>,
    cpus: Cell<CpuSet>,
}"##,
    r##"impl Placement {
    /// A placement whose policy places nothing.
    pub fn new(registry: &UpstreamRegistry) -> Arc<Self> {
        Arc::new(Self {
            policy: SetBeforeStart::new(Box::new(no_placement)),
            cpus: registry.cell(),
        })
    }

    /// Sets the policy.
    ///
    /// # Safety
    ///
    /// The caller must have exclusive access to the policy during replacement, with no outstanding shared
    /// references. Every later read must synchronize with the replacement. A vertex owner can ensure this by
    /// setting the policy before ingesting any source.
    pub unsafe fn set_policy(
        &self,
        policy: impl Fn(&mut FrameBox, &CpuSet) -> bool + Send + Sync + 'static,
    ) {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.policy.set(Box::new(policy)) };
    }

    /// Publishes the CPUs the policy is given from now on.
    pub fn publish_cpus(&self, registry: &UpstreamRegistry, cpus: CpuSet) {
        registry.set_cell(&self.cpus, Some(Arc::new(cpus)));
    }

    /// Runs the policy on `frame`, reading the CPUs from `view`, the read the caller is already in (a vertex routes a
    /// frame inside a read of its routing generation). Returns whether the policy placed the frame.
    #[inline]
    pub fn apply_in(&self, view: &View<'_>, frame: &mut FrameBox) -> bool {
        self.policy.with_selection(
            || view.get(&self.cpus),
            || &*NO_CPUS,
            |policy, cpus| policy(frame, cpus),
        )
    }

    /// Runs `f` inside one read of the view, with the policy and the CPUs as that read sees them, for a stretch of work
    /// that places many frames (a pull): the view is read once, not for every frame. The read stays open while `f`
    /// runs, so a worker does not take in a newer CPU set until the next read; nothing `f` does through the registry is
    /// held up by it.
    pub fn within<R>(
        &self,
        registry: &Arc<UpstreamRegistry>,
        f: impl FnOnce(&PlacementView<'_>) -> R,
    ) -> R {
        registry.with_view(|view| {
            self.policy.with_selection(
                || view.get(&self.cpus),
                || &*NO_CPUS,
                |policy, cpus| {
                    f(&PlacementView {
                        policy: &**policy,
                        cpus,
                    })
                },
            )
        })
    }

    /// Runs the policy on `frame` in a read of its own; returns whether it placed the frame.
    pub fn apply(&self, registry: &Arc<UpstreamRegistry>, frame: &mut FrameBox) -> bool {
        registry.with_view(|view| self.apply_in(view, frame))
    }
}"##,
    r##"pub struct PlacementView<'a> {
    policy: &'a PlacementPolicy,
    cpus: &'a CpuSet,
}"##,
    r##"impl PlacementView<'_> {
    /// Runs the policy on `frame`: no view is read. Returns whether the policy placed the frame.
    #[inline]
    pub fn apply(&self, frame: &mut FrameBox) -> bool {
        (self.policy)(frame, self.cpus)
    }
}"##,
    r##"impl std::fmt::Debug for Placement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Placement").finish_non_exhaustive()
    }
}"##,
];
const NATIVE_EPOCH: &[&str] = &[
    "pub(in crate::flow_control) type EpochLabel = ();",
    "const _: () = assert!(size_of::<CellEpoch<u8>>() == size_of::<u64>());",
];
const NATIVE_VIEW_STORAGE: &[&str] = &[r##"impl<T> Drop for Held<T> {
    #[inline]
    fn drop(&mut self) {
        self.release_inline();
    }
}"##];
const NATIVE_VERTEX_OPERATIONS: &[&str] = &[
    "use crate::frames::decode_origin;",
    "use crate::utils::math::unsigned_multiply_high;",
];
const NATIVE_SCHEDULE: &[&str] = &["use crate::utils::math::unsigned_multiply_high;"];
// These native adapters own the callbacks, control flow and argument binding.
const NATIVE_BINDINGS: &[(&str, &str)] = &[
    (
        "euhedral-core/src/flow_control/views.rs",
        "767a58fb5b9567bf96e052ecf1117fd95ff65a695fa6ae43e1322738b57ce5bb",
    ),
    (
        "euhedral-core/src/flow_control/edge.rs",
        "7efa27ab1d4619e106a7a1b986512ba9b6c7927d19311eba4f4ea5130dea0ca6",
    ),
    (
        "euhedral-core/src/flow_control/hot_source.rs",
        "211c72bafefe7dbf917623664ea81e524419cd8286fe047f8607b5ebeee7b45f",
    ),
    (
        "euhedral-core/src/flow_control/registry.rs",
        "b96a1c4bc61f9b1bb0d12c5fc29b8779f3f7497002e8184a86837ff96dcf262c",
    ),
    (
        "euhedral-core/src/flow_control/upstream_queue.rs",
        "d237f9384ec10b9f013e5b3f32cfda723017d263a7d8dd858154c700c1c7beb6",
    ),
    (
        "euhedral-core/src/flow_control/vertex.rs",
        "ca8c899c1f069cfc1c3d580d9e95294787fee80a61df8fdbbcf218b9e6c0f5f0",
    ),
];
const NATIVE_RECEIVER: &[&str] = &[
    "use crate::frames::FrameBox;",
    "use crate::generics::FramePusher;",
    "use crate::utils::spin_wait;",
    "pub trait PushHook<T>: Send + Sync {
        fn hook_on_push(&self, frame: T) -> Response<T>;
    }",
    "pub struct LatticeHotReceiver<H> { hook: H, }",
    "impl<H> LatticeHotReceiver<H> {
        pub fn new(hook: H) -> Self { Self { hook } }
        pub fn hook(&self) -> &H { &self.hook }
    }",
    "impl<T, H> FramePusher<T> for LatticeHotReceiver<H>
    where T: Into<FrameBox>, H: PushHook<T>,
    {
        fn push(&self, frame: T) {
            push_with(
                frame,
                |pending| self.hook.hook_on_push(pending),
                |refused| {
                    let mut frame: FrameBox = refused.into();
                    frame.kill();
                },
            );
        }
    }",
];
const NATIVE_MODULE: &[&str] = &[
    "pub mod edge;",
    "pub mod hot_source;",
    "pub mod registry;",
    "pub mod upstream_queue;",
    "pub mod vertex;",
    "pub mod views;",
    "pub use edge::{LatticeEdge, LatticeNode, Retirement};",
    "pub use hot_receiver::{LatticeHotReceiver, PushHook, Response};",
    "pub use hot_source::LatticeHotSource;",
    "pub use placement::{Placement, PlacementPolicy, PlacementView, SetBeforeStart};",
    "pub use registry::{ThreadQueueHandle, UpstreamRegistry};",
    "pub use upstream_queue::{
        Claim, ClaimKey, PullBucketDivisionMode, UpstreamHandle, UpstreamQueue, decay_contention,
    };",
    "pub use vertex::{
        IngestError, LatticeClosed, LatticeVertex, Router, RoutingFunction, RoutingState,
        UpstreamInterceptor, route_by_hash,
    };",
    "pub use views::{Cell, View, ViewHandle};",
];

fn native_item(item: &str) -> Vec<Token> {
    tokens(&format!("#[cfg(not(verus_keep_ghost))] {item}"))
}

pub(super) fn allows_native_item(path: &str, body: &[Token], start: usize) -> bool {
    if path == VIEW_EPOCH && epoch_marker(body, start, "#[cfg(not(verus_keep_ghost))]") {
        return true;
    }
    let items = match path {
        MODULE => NATIVE_MODULE,
        RECEIVER => NATIVE_RECEIVER,
        SCHEDULE => NATIVE_SCHEDULE,
        HOT_SLOT => NATIVE_HOT_SLOT,
        IDENTITY => NATIVE_IDENTITY,
        PLACEMENT => NATIVE_PLACEMENT,
        VIEW_EPOCH => NATIVE_EPOCH,
        VIEW_STORAGE => NATIVE_VIEW_STORAGE,
        EDGE_SLOT => NATIVE_EDGE_SLOT,
        VERTEX_OPERATIONS => NATIVE_VERTEX_OPERATIONS,
        _ => return false,
    };
    items
        .iter()
        .any(|item| unique_item_start(body, &native_item(item)) == Some(start))
}

const TEST_MOUNTS: &[&str] = &[
    r#"#[cfg(test)] #[path = "../../tests/unit/flow_control/testing.rs"] pub(crate) mod testing;"#,
    r#"#[cfg(test)] #[path = "../../tests/unit/flow_control.rs"] mod tests;"#,
];

pub(super) fn allows_test_mount(path: &str, body: &[Token], start: usize) -> bool {
    if path != MODULE {
        return false;
    }
    TEST_MOUNTS
        .iter()
        .any(|item| unique_item_start(body, &tokens(item)) == Some(start))
}

const EPOCH_DECLARATION: &str = r#"pub(in crate::flow_control) struct CellEpoch<T> {
        number: u64,
        #[allow(dead_code, reason = "erased persistent type fact")]
        fact: Tracked<PublicationFact<EpochLabel>>,
        #[cfg(verus_keep_ghost)]
        marker: PhantomData<T>,
        #[cfg(not(verus_keep_ghost))]
        marker: PhantomData<fn(T) -> T>,
    }"#;

fn epoch_marker(body: &[Token], at: usize, attribute: &str) -> bool {
    let declaration = tokens(EPOCH_DECLARATION);
    unique_item_start(body, &declaration).is_some_and(|start| {
        unique_item_start(&declaration, &tokens(attribute))
            .is_some_and(|offset| start + offset == at)
    })
}

pub(super) fn allows_view_proof_item(path: &str, body: &[Token], at: usize) -> bool {
    let declaration = match path {
        VIEW_EPOCH if epoch_marker(body, at, "#[cfg(verus_keep_ghost)]") => return true,
        VIEW_EPOCH => "pub(in crate::flow_control) type EpochLabel = spec_fn(nat) -> bool;",
        VIEW_STORAGE => "pub(super) type LightContents = CellContents<Held<Value>>;",
        "euhedral-core/src/flow_control/views/cold.rs" => {
            "pub(super) type ColdContents = MoveContents<ColdValues>;"
        }
        _ => return false,
    };
    unique_item_start(
        body,
        &tokens(&format!("#[cfg(verus_keep_ghost)] {declaration}")),
    ) == Some(at)
}

const SHARED_FLOW_MOUNTS: &[&str] = &[
    r#"#[path = "base/claim.rs"] mod claim;"#,
    r#"#[path = "edge/flag.rs"] mod edge_flag;"#,
    r#"#[path = "edge/slot.rs"] mod edge_slot;"#,
    r#"#[path = "base/handoff.rs"] mod handoff;"#,
    r#"#[path = "base/identity.rs"] mod identity;"#,
    r#"#[path = "registry/owner.rs"] mod registry_owner;"#,
    r#"#[path = "registry/workers.rs"] mod registry_workers;"#,
    r#"#[path = "upstream_queue/handoff.rs"] mod upstream_handoff;"#,
    r#"#[path = "upstream_queue/schedule.rs"] mod upstream_schedule;"#,
    r#"#[path = "vertex/operations.rs"] mod vertex_operations;"#,
    r#"#[path = "vertex/registration.rs"] mod vertex_registration;"#,
    r#"#[path = "views/storage.rs"] mod view_storage;"#,
    r#"#[path = "registry/wake.rs"] mod wake;"#,
    r#"#[path = "base/routing_policy.rs"] mod routing_policy;"#,
];

fn leaf_mounts(path: &str) -> &'static [&'static str] {
    match path {
        EDGE_SLOT => &[
            r#"#[path = "slot/borrow.rs"] mod borrow;"#,
            r#"#[path = "slot/teardown.rs"] mod teardown;"#,
            r#"#[cfg(verus_keep_ghost)] #[path = "../verus/edge_order.rs"] mod order;"#,
            r#"#[path = "../verus/edge_publication.rs"] mod publication;"#,
        ],
        "euhedral-core/src/flow_control/placement.rs" => {
            &[r#"#[path = "verus/placement_cell.rs"] mod cell_access;"#]
        }
        VIEW_STORAGE => &[
            r#"#[path = "../verus/view_native.rs"] pub(super) mod native;"#,
            r#"#[path = "cold.rs"] pub(super) mod cold;"#,
            r#"#[path = "epoch.rs"] pub(super) mod epoch;"#,
            r#"#[path = "read.rs"] pub(super) mod read;"#,
        ],
        MODULE => SHARED_FLOW_MOUNTS,
        "euhedral-core/src/flow_control/base/handoff.rs" => &[
            r#"#[cfg(verus_keep_ghost)] #[path = "../verus/handoff_setup.rs"] mod handoff_setup;"#,
        ],
        "euhedral-core/src/flow_control/registry/workers.rs" => &[
            r#"#[cfg(verus_keep_ghost)] #[path = "../verus/registry_broadcast.rs"] mod broadcast;"#,
        ],
        _ => &[],
    }
}

pub(super) fn allows_leaf_mount(path: &str, body: &[Token], at: usize) -> bool {
    leaf_mounts(path).iter().any(|item| {
        let declaration = tokens(item);
        unique_item_start(body, &declaration).is_some_and(|start| {
            declaration
                .iter()
                .position(|token| token.text == "path")
                .is_some_and(|offset| start + offset == at)
        })
    })
}

fn reviewed_item(source: &Source, body: &[Token], item: &str) -> bool {
    let declaration = tokens(item);
    let Some(start) = unconditional_item_start(body, &declaration) else {
        return false;
    };
    let Some((_, path)) = item.split_once("#[path = ") else {
        return true;
    };
    let Some((literal, _)) = path.split_once(']') else {
        return false;
    };
    let Some(offset) = declaration.iter().position(|token| token.text == "path") else {
        return false;
    };
    let line = body[start + offset].line;
    source.text.lines().nth(line - 1).is_some_and(|line| {
        line.trim()
            .strip_prefix("#[path = ")
            .and_then(|attribute| attribute.strip_suffix(']'))
            == Some(literal)
    })
}

pub(super) fn allows_identity_retry(path: &str, body: &[Token], start: usize) -> bool {
    path == IDENTITY
        && unique_item_start(
            body,
            &tokens(
                "#[verifier::exec_allows_no_decreases_clause] pub(super) fn try_allocate_with_receipt(&self)
                -> (outcome: (Option<u64>, Tracked<Option<AllocationReceipt<Label>>>))",
            ),
        ) == Some(start)
}

pub(super) fn allows_view_clone(path: &str, body: &[Token], start: usize) -> bool {
    path == VIEW_STORAGE
        && unique_item_start(body, &tokens(
            "#[cfg_attr(not(verus_keep_ghost), derive(Clone))] pub(super) struct SnapshotEntry<T> {
                pub(super) epoch: u64, pub(super) value: T,
            }",
        )) == Some(start)
}

pub(super) fn allows_initialized_slot(path: &str, body: &[Token], at: usize) -> bool {
    if path != VIEW_STORAGE {
        return false;
    }
    [
        "let entry = unsafe { self.inline[i].assume_init_ref() };",
        "let _value = unsafe { slot.assume_init() };",
    ]
    .iter()
    .any(|statement| {
        let statement = tokens(statement);
        unique_item_start(body, &statement).is_some_and(|start| {
            let offset = at.checked_sub(start);
            offset
                .and_then(|offset| statement.get(offset))
                .is_some_and(|token| token.text.starts_with("assume_init"))
        })
    })
}

pub(super) fn allows_flow_loop_invariant(path: &str, body: &[Token], start: usize) -> bool {
    let (method, expected) = match path {
        "euhedral-core/src/flow_control/upstream_queue/handoff.rs" => (
            "flush_dequeued",
            r#"#[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            queue.linked(),
            queue.session() == old(queue).session(),
            entries@.len() <= old(entries)@.len(),
            queue.budget() >= 2 * entries@.len(),
            queue.budget() + 2 * trace.len() == old(queue).budget(),
            trace.len() + entries@.len() == old(entries)@.len(),
            offers.len() == trace.len(),
            forall|i: int| 0 <= i < trace.len() ==>
                #[trigger] queue.session().published_offer(&offers[i], trace[i].payload()),
            entries@.to_multiset().add(trace.to_multiset()) =~= old(entries)@.to_multiset(),
            forall|hash: u64| #[trigger] mix.requires((hash,)),
            forall|i: int| 0 <= i < entries@.len()
                ==> #[trigger] entries@[i].from_session(&queue.session()),
        decreases entries@.len()
    ))]
    while entries.len() > 1 {"#,
        ),
        "euhedral-core/src/flow_control/registry/workers.rs" => (
            "publish_all_registered",
            r#"#[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index <= workers@.len(),
            forall|i: int| 0 <= i < workers@.len() ==> #[trigger] make_entry.requires((workers@[i].queue_id,)),
            forall|i: int| initial.contains_key(i) <==> 0 <= i < workers@.len(),
            forall|i: int| 0 <= i < workers@.len() ==> #[trigger] can_publish(&workers@[i].producer, initial[i])
                && initial[i].1.remaining() >= 2,
            forall|i: int| access.contains_key(i) <==> 0 <= i < workers@.len(),
            forall|i: int| receipts.contains_key(i) <==> 0 <= i < index,
            forall|i: int| index <= i < workers@.len() ==> #[trigger] access[i] == initial[i],
            forall|i: int| 0 <= i < index ==> {
                &&& #[trigger] can_publish(&workers@[i].producer, access[i])
                &&& access[i].0 == initial[i].0
                &&& access[i].2 == initial[i].2
                &&& access[i].1.remaining() == initial[i].1.remaining() - 2
                &&& access[i].3@.contains(initial[i].3@)
                &&& receipts[i].1.accepted()
                &&& access[i].0.published_offer(&receipts[i].1, receipts[i].0@)
                &&& make_entry.ensures((workers@[i].queue_id,), receipts[i].0@)
            },
        decreases workers@.len() - index,
    ))]
    while index < workers.len() {"#,
        ),
        _ => return false,
    };
    unique_item_start(body, &tokens(expected)) == Some(start)
        && super::rules::method_body(body, method)
            .is_some_and(|method| method.iter().any(|token| std::ptr::eq(token, &body[start])))
}

pub(super) fn allows_service_run_invariant(path: &str, body: &[Token], start: usize) -> bool {
    if path != "euhedral-core/src/flow_control/upstream_queue/handoff.rs" {
        return false;
    }
    let expected = tokens(
        r##"#[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ready(),
                origin.handles.session() == old(self).handles.session(),
                origin.shuffle@ == old(self).shuffle@,
            origin.pending_stopped == old(self).pending_stopped,
            origin.nonproductive_count == if completion_observed == Some(true) {
                removed_count(old(self).nonproductive_count, old(self).pending.unwrap().payload().productive)
            } else { old(self).nonproductive_count },
            if pulling && !old(self).pending_stopped {
                &&& origin.pending.is_none()
                &&& completion_observed.is_some() == old(self).pending.is_some()
                &&& completion_observed matches Some(observed) ==> old(self).pending matches Some(entry)
                    && old(hooks).completed_observation(&entry.payload().handle, observed)
                &&& routed.is_some() <==> completion_observed == Some(false)
            } else {
                &&& origin.pending == old(self).pending
                &&& routed.is_none()
                &&& completion_observed.is_none()
            },
            routed matches Some(receipt) ==> old(self).pending matches Some(entry)
                && origin.handles.session().published_offer(&receipt, entry.payload()),
            origin.handles.budget() + if routed.is_some() { 2nat } else { 0nat } == old(self).handles.budget(),
            trace.len() == 0 ==> *self == origin && *hooks == *old(hooks),
            trace.len() > 0 ==> trace[0].before == origin && trace.last().after == *self
                && trace[0].selection_hooks == *old(hooks) && trace.last().release_hooks == *hooks,
            offers.len() == trace.len(),
            forall|i: int| 0 <= i < trace.len() ==>
                #[trigger] trace[i].valid(pulling) && trace[i].authenticated(offers[i]),
            forall|i: int| 0 < i < trace.len() ==> (#[trigger] trace[i]).before == trace[i - 1].after
                && trace[i].selection_hooks == trace[i - 1].release_hooks,

                bucket > 0, cap > 0,
                cap == handle_count as int + 1,
                max_attempts == (demand as int + 1) * cap,
                max_attempts <= u64::MAX as int,
                old(self).nonproductive_count as int + demand as int <= u64::MAX as int,
                old(self).handles.budget() as int >= 4 * old(self).shuffle_window as int
                    + 2 * (max_attempts + old(self).shuffle@.len() as int + 1),
                self.handles.session() == old(self).handles.session(),
                self.shuffle_window == old(self).shuffle_window,
                total as int + remaining as int <= demand as int,
                cycles <= handle_count,
                totals(trace) == (total as int, attempts as int, failed as int),
                failed <= attempts,
                attempts as int <= (demand as int - remaining as int) * (handle_count as int + 1) + cycles as int,
                self.nonproductive_count as int <= old(self).nonproductive_count as int
                    + demand as int - remaining as int,
                self.handles.budget() as int + 2 * attempts as int
                    + 2 * old(self).shuffle@.len() as int + 2 >= old(self).handles.budget() as int
                    + 2 * self.shuffle@.len() as int,
                forall|hash: u64| #[trigger] mix.requires((hash,)),
        ))]
        while cycles < handle_count && remaining > 0 {"##,
    );
    unique_item_start(body, &expected) == Some(start)
        && super::rules::method_body(body, "run")
            .is_some_and(|method| method.iter().any(|token| std::ptr::eq(token, &body[start])))
}

pub(super) fn allows_registry_seed_invariant(path: &str, body: &[Token], start: usize) -> bool {
    if path != "euhedral-core/src/flow_control/registry/workers.rs" {
        return false;
    }
    let expected = tokens(
        r##"#[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= seeds@.len(),
                session == initial.0,
                observer == initial.2,
                session.matches_producer(&worker.producer),
                !session.is_bounded(),
                session.owns_budget(&budget),
                session.observer_ready(&observer, view@),
                view@.contains(initial.3@),
                initial.1.remaining() >= 2 * seeds@.len(),
                budget.remaining() == initial.1.remaining() - 2 * index,
                forall|i: int| 0 <= i < seeds@.len() ==> #[trigger] make_entry.requires((&seeds@[i],)),
                forall|i: int| receipts.contains_key(i) <==> 0 <= i < index,
                forall|i: int| 0 <= i < index ==> {
                    &&& #[trigger] receipts[i].1.accepted()
                    &&& session.published_offer(&receipts[i].1, receipts[i].0@)
                    &&& make_entry.ensures((&seeds@[i],), receipts[i].0@)
                },
            decreases seeds@.len() - index,
        ))]
        while index < seeds.len() {"##,
    );
    unique_item_start(body, &expected) == Some(start)
        && super::rules::method_body(body, "register_seeded")
            .is_some_and(|method| method.iter().any(|token| std::ptr::eq(token, &body[start])))
}

pub(super) fn allows_roster_custody(path: &str, body: &[Token], at: usize) -> bool {
    if path != "euhedral-core/src/flow_control/registry/workers.rs" {
        return false;
    }
    [
        r#"pub(super) struct WorkerRoster<T, E> {
            workers: Vec<Worker<T, E>>,
            #[cfg(verus_keep_ghost)]
            #[allow(dead_code, reason = "erased publication custody")]
            publication: Tracked<WorkerOffers<E>>,
        }"#,
        "Self { workers: Vec::new(),
            #[cfg(verus_keep_ghost)] publication: Tracked(publication),
        }",
    ]
    .iter()
    .any(|item| {
        let item = tokens(item);
        let marker = tokens("#[cfg(verus_keep_ghost)]");
        unique_item_start(body, &item).is_some_and(|start| {
            unique_item_start(&item, &marker).is_some_and(|offset| start + offset == at)
        })
    })
}

pub(super) fn allows_service_retry(path: &str, body: &[Token], start: usize) -> bool {
    path == "euhedral-core/src/flow_control/upstream_queue/handoff.rs"
        && unique_item_start(
            body,
            &tokens(
                r##"#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[allow(
        clippy::collapsible_if,
        reason = "Verus checks the pending take without a let chain"
    )]
    pub(super) fn run<Hooks: ServiceHooks<H>>(
        &mut self,
        hooks: &mut Hooks,
        demand: u64,
        bucket: u64,
        handle_count: u64,
        pulling: bool,
        mix: impl Fn(u64) -> u64 + Copy,
    ) -> (u64, u64, u64) {"##,
            ),
        ) == Some(start)
}

pub(super) fn allows_upstream_custody(path: &str, body: &[Token], at: usize) -> bool {
    if path != "euhedral-core/src/flow_control/upstream_queue/handoff.rs" {
        return false;
    }
    [
        "pub(super) struct Dequeued<H> {
            entry: QueueEntry<H>,
            #[cfg(verus_keep_ghost)]
            receipt: Tracked<MpDequeue<QueueEntry<H>, TaggedSlot<QueueEntry<H>>>>,
        }",
        r#"pub(super) struct UpstreamHandoff<T> {
            consumer: Consumer<QueueEntry<T>, Single>,
            producer: Producer<QueueEntry<T>, Multi>,
            #[allow(dead_code, reason = "erased queue custody")]
            #[cfg(verus_keep_ghost)]
            setup: Tracked<super::handoff::QueueStart<QueueEntry<T>>>,
        }"#,
        "Self { consumer, producer,
            #[cfg(verus_keep_ghost)] setup: verus_exec_expr! { Tracked(setup) },
        }",
        "Some(Dequeued { entry,
            #[cfg(verus_keep_ghost)] receipt: verus_exec_expr! { Tracked(receipt) },
        })",
    ]
    .iter()
    .any(|item| {
        let item = tokens(item);
        let marker = tokens("#[cfg(verus_keep_ghost)]");
        unique_item_start(body, &item).is_some_and(|start| {
            unique_item_start(&item, &marker).is_some_and(|offset| start + offset == at)
        })
    })
}

pub(super) fn routing_levels(body: &[Token]) -> bool {
    let mount = tokens("verus! {");
    unconditional_item_start(body, &mount).is_some()
        && unique_item_body(body, "verus! {").is_some_and(|block| {
            let implementation = tokens(
                "impl RoutingPolicy {
                    pub const fn level(self) -> (level: u8)
                        ensures level == self.spec_level(),
                    {
                        match self {
                            Self::Anywhere => 0,
                            Self::SocketLocal => 1,
                            Self::CacheLocal => 2,
                        }
                    }
                }",
            );
            let scope = &block[..block.len() - 1];
            unconditional_item_start(scope, &implementation).is_some()
        })
}

fn shared_root_mount(mut body: &[Token]) -> bool {
    // These inner attributes set a feature or a lint; neither can switch modules.
    for (condition, attribute) in [("verus_keep_ghost", "feature"), ("test", "allow")] {
        let head = [
            "#", "!", "[", "cfg_attr", "(", condition, ",", attribute, "(",
        ];
        if !body
            .iter()
            .take(head.len())
            .map(|token| token.text.as_str())
            .eq(head)
        {
            continue;
        }
        let close = super::rules::close_of(body, head.len() - 1);
        if !body
            .get(close + 1..close + 3)
            .is_some_and(|end| end.iter().map(|token| token.text.as_str()).eq([")", "]"]))
        {
            return false;
        }
        body = &body[close + 3..];
    }
    unique_item_start(body, &tokens("mod flow_control")).is_some()
        && unconditional_item_start(body, &tokens("pub mod flow_control;")).is_some()
        && !body.windows(4).any(|site| {
            site.iter()
                .map(|token| token.text.as_str())
                .eq(["mod", "r", "#", "flow_control"])
        })
        && !super::rules::can_introduce_module_macro(body)
}

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, native_items, shared_item) in [
        (VIEW_EPOCH, NATIVE_EPOCH, "verus! {"),
        (MODULE, NATIVE_MODULE, "pub mod hot_receiver;"),
        (RECEIVER, NATIVE_RECEIVER, "verus! {"),
        (SCHEDULE, NATIVE_SCHEDULE, "verus! {"),
        (HOT_SLOT, NATIVE_HOT_SLOT, "verus! {"),
        (IDENTITY, NATIVE_IDENTITY, "verus! {"),
        (
            PLACEMENT,
            NATIVE_PLACEMENT,
            r#"#[path = "verus/placement_cell.rs"] mod cell_access;"#,
        ),
        (
            VIEW_STORAGE,
            NATIVE_VIEW_STORAGE,
            r#"#[path = "../verus/view_native.rs"] pub(super) mod native;"#,
        ),
        (EDGE_SLOT, NATIVE_EDGE_SLOT, "verus! {"),
        (VERTEX_OPERATIONS, NATIVE_VERTEX_OPERATIONS, "verus! {"),
    ] {
        let Some(source) = sources.iter().find(|source| source.path == path) else {
            problems.push(format!("{path}:1: missing flow-control proof source"));
            continue;
        };
        let body = tokens(&source.text);
        if !reviewed_item(source, &body, shared_item)
            || native_items.iter().any(|item| {
                !reviewed_item(
                    source,
                    &body,
                    &format!("#[cfg(not(verus_keep_ghost))] {item}"),
                )
            })
        {
            problems.push(format!(
                "{path}:1: flow-control module mount or native adapter differs from the reviewed source"
            ));
        }
    }
    if !sources
        .iter()
        .find(|source| source.path == VIEW_EPOCH)
        .is_some_and(|source| {
            let body = tokens(&source.text);
            unique_item_body(&body, "verus! {").is_some_and(|block| {
                let scope = &block[..block.len() - 1];
                unconditional_item_start(scope, &tokens(EPOCH_DECLARATION)).is_some()
            })
        })
    {
        problems.push(format!(
            "{VIEW_EPOCH}:1: CellEpoch must retain the invariant native marker in its shared declaration"
        ));
    }
    for path in [
        MODULE,
        EDGE_SLOT,
        PLACEMENT,
        VIEW_STORAGE,
        "euhedral-core/src/flow_control/base/handoff.rs",
        "euhedral-core/src/flow_control/registry/workers.rs",
    ] {
        if !sources
            .iter()
            .find(|source| source.path == path)
            .is_some_and(|source| {
                let body = tokens(&source.text);
                let tests = if path == MODULE { TEST_MOUNTS } else { &[] };
                leaf_mounts(path).iter().chain(tests).all(|item| {
                    if path == EDGE_SLOT && NATIVE_EDGE_SLOT.contains(item) {
                        return true;
                    }
                    reviewed_item(source, &body, item)
                })
            })
        {
            problems.push(format!(
                "{path}:1: explicit flow-control module paths differ from their reviewed declarations"
            ));
        }
    }
    let root = "euhedral-core/src/lib.rs";
    if !sources
        .iter()
        .find(|source| source.path == root)
        .is_some_and(|source| shared_root_mount(&tokens(&source.text)))
    {
        problems.push(format!(
            "{root}:1: expected one active flow-control root declaration"
        ));
    }
    if !sources
        .iter()
        .find(|source| source.path == MODULE)
        .is_some_and(|source| {
            let body = tokens(&source.text);
            [
                "pub mod placement;",
                "pub use routing_policy::RoutingPolicy;",
            ]
            .iter()
            .all(|item| reviewed_item(source, &body, item))
        })
    {
        problems.push(format!(
            "{MODULE}:1: shared flow-control mounts differ from their reviewed declarations"
        ));
    }
    let math = "euhedral-core/src/utils/math.rs";
    if !sources
        .iter()
        .find(|source| source.path == math)
        .is_some_and(|source| {
            let body = tokens(&source.text);
            [
                r#"#[path = "math/multiply_high.rs"] mod multiply_high;"#,
                "pub use multiply_high::unsigned_multiply_high;",
            ]
            .iter()
            .all(|item| reviewed_item(source, &body, item))
        })
    {
        problems.push(format!(
            "{math}:1: multiply-high must re-export the verified function"
        ));
    }
    type NativeMethod = (&'static str, &'static str);
    let registration_bindings: &[(&str, &str, &[NativeMethod])] = &[
        (
            "euhedral-core/src/flow_control/registry.rs",
            "impl UpstreamRegistry {",
            &[
                (
                    "pub(super) fn count_handle(&self) {",
                    "self.upstream_count.increment_and_get(); }",
                ),
                (
                    "pub(super) fn publish_counted_handle(&self, handle: Arc<dyn UpstreamHandle>) {",
                    "self.publish_handle(handle, false); }",
                ),
                (
                    "pub fn remove_handle(&self) {",
                    "self.upstream_count.decrement_and_get(); }",
                ),
            ],
        ),
        (
            "euhedral-core/src/flow_control/vertex.rs",
            "impl UpstreamInterceptor {",
            &[
                (
                    "fn register_handle(&self, handle: Arc<dyn UpstreamHandle>) {",
                    "let _ = self.registration.publish(
                        handle,
                        |_| self.registry.count_handle(),
                        |_| self.registry.remove_handle(),
                        |handle| {
                            let mut abort = RegistrationAbort { interceptor: self, armed: true, };
                            self.registry.publish_counted_handle(handle);
                            abort.armed = false;
                        },
                    ); }",
                ),
                (
                    "fn finish_with(&self, on_first: impl FnOnce()) -> bool {",
                    "self.registration.finish(|_| self.registry.remove_handle(), on_first).0 }",
                ),
            ],
        ),
    ];
    for (path, owner, bindings) in registration_bindings {
        if !sources
            .iter()
            .find(|source| source.path == *path)
            .is_some_and(|source| {
                let body = tokens(&source.text);
                unconditional_item_start(&body, &tokens(owner)).is_some()
                    && unique_item_body(&body, owner).is_some_and(|implementation| {
                        let methods = &implementation[..implementation.len() - 1];
                        bindings
                            .iter()
                            .all(|(head, body)| unconditional_module_item(methods, head, body))
                    })
            })
        {
            problems.push(format!(
                "{path}:1: registration count adapters differ from their reviewed bindings"
            ));
        }
    }
    for (path, digest) in NATIVE_BINDINGS {
        if !sources
            .iter()
            .find(|source| source.path == *path)
            .is_some_and(|source| super::sha256(source.text.as_bytes()) == *digest)
        {
            problems.push(format!(
                "{path}:1: native flow-control adapter differs from its reviewed source"
            ));
        }
    }
    if !sources
        .iter()
        .find(|source| source.path == EDGE_TEARDOWN)
        .is_some_and(|source| super::sha256(source.text.as_bytes()) == EDGE_TEARDOWN_SHA)
    {
        problems.push(format!(
            "{EDGE_TEARDOWN}:1: edge teardown adapter differs from its reviewed binding"
        ));
    }
    problems
}
