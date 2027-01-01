//! Guard the flow-control module mounts and native receiver adapter.

use super::Source;
use super::rules::{unconditional_item_start, unique_item_body, unique_item_start};
use super::tokens::{Token, tokens};

const MODULE: &str = "euhedral-core/src/flow_control/mod.rs";
const RECEIVER: &str = "euhedral-core/src/flow_control/hot_receiver.rs";
const SCHEDULE: &str = "euhedral-core/src/flow_control/upstream_schedule.rs";
const QUEUE: &str = "euhedral-core/src/flow_control/upstream_queue.rs";
const HOT_SLOT: &str = "euhedral-core/src/flow_control/hot_source/slot.rs";
const IDENTITY: &str = "euhedral-core/src/flow_control/identity.rs";
const VIEW_STORAGE: &str = "euhedral-core/src/flow_control/view_storage.rs";
const EDGE_SLOT: &str = "euhedral-core/src/flow_control/edge_slot.rs";
const EDGE_TEARDOWN: &str = "euhedral-core/src/flow_control/edge_slot/teardown.rs";
const EDGE_TEARDOWN_SHA: &str = "1889eeb65e6f8f622d709ae963595e48f1b1cafd92ec784249e74d8e5eb19d88";
const NATIVE_EDGE_SLOT: &[&str] = &[r#"#[path = "edge_slot/teardown.rs"] mod teardown;"#];
const VERTEX_OPERATIONS: &str = "euhedral-core/src/flow_control/vertex/operations.rs";
const NATIVE_HOT_SLOT: &[&str] = &[
    "use super::word::{Refusal, State, classify};",
    "use crate::frames::box_owner::BoxOwner;",
    "impl<T> Default for Slot<T> {
        fn default() -> Self { Self::new() }
    }",
];
const NATIVE_IDENTITY: &[&str] = &["impl IdentityAllocator {
    pub(super) fn allocate(&self) -> u64 {
        self.try_allocate().expect(\"flow control identities exhausted\")
    }
}"];
const NATIVE_VIEW_STORAGE: &[&str] = &["impl<T> Drop for Held<T> {
    #[inline]
    fn drop(&mut self) { self.release_inline(); }
}"];
const NATIVE_VERTEX_OPERATIONS: &[&str] = &["use crate::utils::math::unsigned_multiply_high;"];
const NATIVE_SCHEDULE: &[&str] = &["use crate::utils::math::unsigned_multiply_high;"];
const NATIVE_BINDINGS: &[(&str, &[&str])] = &[
    (
        "euhedral-core/src/flow_control/edge.rs",
        &[
            "use super::edge_flag::EdgeFlag;",
            "use super::edge_slot::EdgeSlot;",
            "let (outcome, _, _, _) = self.downstream.attach_and_notify(
            &self.closed, &self.told, Downstream::Receiver(receiver),
            Downstream::receiver, LatticeReceiver::on_complete,
        );",
            "self.downstream.close_and_notify(
            &self.closed, &self.told, Downstream::receiver, LatticeReceiver::on_complete,
        ).0",
            "self.downstream.send(&self.closed, frame, |downstream, frame| match downstream {
            Downstream::Vertex(vertex) => vertex.push_in_view(view, frame),
            Downstream::Cache(cache) => cache.push_direct(frame),
            Downstream::Receiver(receiver) => receiver.push(frame),
            Downstream::CustomNode(node) => node.push(frame),
            Downstream::Edge(next) => LatticeVertex::push_edge_in_view_loop(view, next, frame),
        });",
        ],
    ),
    (
        "euhedral-core/src/flow_control/hot_source.rs",
        &[
            r#"#[path = "hot_source/slot.rs"] mod slot;"#,
            r#"#[path = "hot_source/word.rs"] mod word;"#,
            "use slot::Slot;",
            "let installed = self.downstream.attach(link);",
            "let word = self.downstream.close(COMPLETE).0; word::finish(",
        ],
    ),
    (
        "euhedral-core/src/flow_control/registry.rs",
        &[
            "let (producer, handoff) = UpstreamHandoff::new(HANDLE_QUEUE_CHUNK, pooled_chunks);",
            "while !drain_step(
                &self.wake_handles.threads, &self.wake_handles.pending,
                || self.wake_epoch.load(Ordering::SeqCst),
                |threads| {
                    for worker in threads.iter() {
                        if worker.id() != current { worker.unpark(); }
                    }
                },
            ) {}",
            "append_worker(&mut state.workers, worker);",
            "publish_all_registered(&state.workers, || Entry::new(handle.clone()));",
            "if withdraw_worker(&mut state.workers, queue_id).is_none() {",
        ],
    ),
    (
        "euhedral-core/src/flow_control/vertex.rs",
        &[
            "let active_fast = materialize_routes(
            &mappings, &mut table.active_indexes, &mut table.handles,
            |id| {
                let handle = handles[id].clone().expect(\"validated above\");
                let fast = FastNode::from_node(handle.clone());
                (handle, fast)
            },
        );",
            "forward_placed_frame(
            frame, redirect,
            |frame| vertex.core.route_frame(registry, frame, false).is_ok(),
            |routed| note_routed_push(self.claim_key.id(), routed),
            &mut *consumer,
        );",
        ],
    ),
];
const NATIVE_QUEUE_CALLS: &[(&str, &str)] = &[
    (
        "reclassify",
        "self.nonproductive_count =
        reclassified_count(self.nonproductive_count, entry.productive(), productive);
        entry.set_productive(productive);",
    ),
    (
        "flush_shuffle",
        "flush_dequeued(
            &mut self.handles, &mut self.shuffle, &mut self.seed, hasher_api::mix,
        );",
    ),
    (
        "service_cycle",
        r#"let selection = select_for_service(
            &mut self.handles,
            &mut self.pending_request,
            &mut self.shuffle,
            &mut self.seed,
            self.shuffle_window,
            pull.is_some(),
            hasher_api::mix,
            FastHandle::is_complete,
            FastHandle::try_acquire,
        );
        let (_, outcome) = dispatch_selected(
            self,
            selection,
            |queue, entry| {
                queue.observe_removal(&entry);
                queue
            },
            |queue, acquired, request| {
                let pulled = Acquired::new(queue, acquired).service(pull.as_mut(), request);
                (queue, pulled)
            },
            attempts,
            failed,
            bucket,
            limit,
        );
        outcome"#,
    ),
    (
        "pull_buckets",
        "pull_bucket(
        demand, self.pull_bucket_target.get(), self.cached_up_count,
        self.pull_bucket_division_mode == PullBucketDivisionMode::Ceil,
    )",
    ),
    (
        "scale_acquire_contention",
        "super::upstream_schedule::scale_acquire_contention(
        failed, attempts, ACQUIRE_CONTENTION_SCALE)",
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
    "pub mod placement;",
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
    let items = match path {
        MODULE => NATIVE_MODULE,
        RECEIVER => NATIVE_RECEIVER,
        SCHEDULE => NATIVE_SCHEDULE,
        HOT_SLOT => NATIVE_HOT_SLOT,
        IDENTITY => NATIVE_IDENTITY,
        VIEW_STORAGE => NATIVE_VIEW_STORAGE,
        EDGE_SLOT => NATIVE_EDGE_SLOT,
        VERTEX_OPERATIONS => NATIVE_VERTEX_OPERATIONS,
        _ => return false,
    };
    items
        .iter()
        .any(|item| unique_item_start(body, &native_item(item)) == Some(start))
}

pub(super) fn allows_test_mount(path: &str, body: &[Token], start: usize) -> bool {
    if path != MODULE {
        return false;
    }
    [
        r#"#[cfg(test)] #[path = "../../tests/unit/flow_control/testing.rs"] pub(crate) mod testing;"#,
        r#"#[cfg(test)] #[path = "../../tests/unit/flow_control.rs"] mod tests;"#,
    ]
    .iter()
    .any(|item| unique_item_start(body, &tokens(item)) == Some(start))
}

pub(super) fn allows_leaf_mount(path: &str, body: &[Token], at: usize) -> bool {
    let mounts: &[&str] = match path {
        EDGE_SLOT => &[
            r#"#[path = "edge_slot/borrow.rs"] mod borrow;"#,
            r#"#[path = "edge_slot/teardown.rs"] mod teardown;"#,
            r#"#[path = "verus/edge_order.rs"] mod order;"#,
            r#"#[path = "verus/edge_publication.rs"] mod publication;"#,
        ],
        MODULE => &[r#"#[path = "vertex/operations.rs"] mod vertex_operations;"#],
        "euhedral-core/src/flow_control/handoff.rs" => {
            &[r#"#[path = "verus/handoff_setup.rs"] mod handoff_setup;"#]
        }
        "euhedral-core/src/flow_control/registry_workers.rs" => {
            &[r#"#[path = "verus/registry_broadcast.rs"] mod broadcast;"#]
        }
        _ => return false,
    };
    mounts
        .iter()
        .any(|item| unique_item_start(body, &tokens(item)) == at.checked_sub(2))
}

pub(super) fn allows_identity_retry(path: &str, body: &[Token], start: usize) -> bool {
    path == IDENTITY
        && unique_item_start(
            body,
            &tokens(
                "#[verifier::exec_allows_no_decreases_clause] pub(super) fn try_allocate_with_receipt(&self)
                -> (outcome: (Option<u64>, Tracked<Option<AllocationReceipt>>))",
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
        "euhedral-core/src/flow_control/upstream_handoff.rs" => (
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
        "euhedral-core/src/flow_control/registry_workers.rs" => (
            "publish_all_registered",
            r#"#[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index <= workers@.len(),
            make_entry.requires(()),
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
                &&& make_entry.ensures((), receipts[i].0@)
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

pub(super) fn allows_service_retry(path: &str, body: &[Token], start: usize) -> bool {
    path == SCHEDULE
        && unique_item_start(
            body,
            &tokens(
                "#[verifier::exec_allows_no_decreases_clause]
            pub(super) fn run_service<State>(
                mut state: State, demand: u64,
                handle_count: impl Fn(&State) -> u64,
                step: impl Fn(State, u64) -> (State, ServiceCycle),
            ) -> (result: (State, u64))",
            ),
        ) == Some(start)
}

pub(super) fn allows_upstream_custody(path: &str, body: &[Token], at: usize) -> bool {
    if path != "euhedral-core/src/flow_control/upstream_handoff.rs" {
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

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let mut problems = Vec::new();
    for (path, native_items, shared_item) in [
        (MODULE, NATIVE_MODULE, "pub mod hot_receiver;"),
        (RECEIVER, NATIVE_RECEIVER, "verus! {"),
        (SCHEDULE, NATIVE_SCHEDULE, "verus! {"),
        (HOT_SLOT, NATIVE_HOT_SLOT, "verus! {"),
        (IDENTITY, NATIVE_IDENTITY, "verus! {"),
        (VIEW_STORAGE, NATIVE_VIEW_STORAGE, "verus! {"),
        (EDGE_SLOT, NATIVE_EDGE_SLOT, "verus! {"),
        (VERTEX_OPERATIONS, NATIVE_VERTEX_OPERATIONS, "verus! {"),
    ] {
        let Some(source) = sources.iter().find(|source| source.path == path) else {
            problems.push(format!("{path}:1: missing flow-control proof source"));
            continue;
        };
        let body = tokens(&source.text);
        if unconditional_item_start(&body, &tokens(shared_item)).is_none()
            || native_items
                .iter()
                .any(|item| unique_item_start(&body, &native_item(item)).is_none())
        {
            problems.push(format!(
                "{path}:1: flow-control module mount or native adapter differs from the reviewed source"
            ));
        }
    }
    let root = "euhedral-core/src/lib.rs";
    if !sources
        .iter()
        .find(|source| source.path == root)
        .is_some_and(|source| {
            unique_item_start(
                &tokens(&source.text),
                &tokens("pub mod control_plane; pub mod flow_control;"),
            )
            .is_some()
        })
    {
        problems.push(format!(
            "{root}:1: flow-control module is not shared by both builds"
        ));
    }
    for (path, items) in [(
        MODULE,
        &[
            "mod routing_policy;",
            "pub use routing_policy::RoutingPolicy;",
        ],
    )] {
        if !sources
            .iter()
            .find(|source| source.path == path)
            .is_some_and(|source| {
                let body = tokens(&source.text);
                items
                    .iter()
                    .all(|item| unconditional_item_start(&body, &tokens(item)).is_some())
            })
        {
            problems.push(format!(
                "{path}:1: flow-control policy is not mounted in both builds"
            ));
        }
    }
    if !sources.iter().find(|source| source.path == QUEUE).is_some_and(|source| {
        let body = tokens(&source.text);
        [
            r#"use super::upstream_handoff::{
    AcquiredEntry, Dequeued, QueueEntry, UpstreamHandoff, dispatch_selected, flush_dequeued,
    return_acquired, select_for_service,
};"#,
            "use super::upstream_schedule::{
                ServiceCycle, pull_bucket, pull_outcome, reclassified_count, run_service,
            };",
            "if demand == 0 { return 0; }
            if self.cached_up_count == 0 {
                self.remove_completed_handles();
                return 0;
            }",
            "let ((queue, _, attempts, failed), total) = run_service(
                (self, pull, 0, 0), demand, |state| state.0.cached_up_count,
                |(queue, mut pull, mut attempts, mut failed), limit| {
                    let outcome = queue.service_cycle(&mut pull, &mut attempts, &mut failed, bucket, limit);
                    ((queue, pull, attempts, failed), outcome)
                },
            ); queue.record_acquisition_cycle(attempts, failed); queue.flush_shuffle(); total",
            r#"let Some(acquired) = self.acquired.take() else {
            return;
        };
        return_acquired(
            &mut self.queue.handles,
            &mut self.queue.pending_request,
            &mut self.queue.pending_stopped,
            &mut self.queue.shuffle,
            &mut self.queue.seed,
            self.queue.shuffle_window,
            hasher_api::mix,
            acquired,
            self.hold_for_request,
            self.stopped,
            |entry, claim| entry.handle().release(claim),
        );"#,
            "let (pulled, hold, productive) = pull_outcome(
                result, stopped, was_productive, result == Some(0) && !stopped && observing.pushed(),
            ); *hold_for_request = hold; (pulled, productive)",

        ]
        .iter()
        .all(|site| unique_item_start(&body, &tokens(site)).is_some())
            && NATIVE_QUEUE_CALLS.iter().all(|(method, site)| {
                super::rules::method_body(&body, method)
                    .is_some_and(|body| unique_item_start(body, &tokens(site)).is_some())
            })
    }) {
        problems.push(format!("{QUEUE}:1: upstream scheduling calls differ from the audited adapter"));
    }
    let math = "euhedral-core/src/utils/math.rs";
    if !sources
        .iter()
        .find(|source| source.path == math)
        .is_some_and(|source| {
            let body = tokens(&source.text);
            unique_item_start(
                &body,
                &tokens(
                    r#"
            #[path = "math/multiply_high.rs"] mod multiply_high;
            pub use multiply_high::unsigned_multiply_high;
        "#,
                ),
            )
            .is_some()
        })
    {
        problems.push(format!(
            "{math}:1: multiply-high must re-export the verified function"
        ));
    }
    for (path, sites) in NATIVE_BINDINGS {
        if !sources
            .iter()
            .find(|source| source.path == *path)
            .is_some_and(|source| {
                let body = tokens(&source.text);
                sites
                    .iter()
                    .all(|site| unique_item_start(&body, &tokens(site)).is_some())
            })
        {
            problems.push(format!(
                "{path}:1: flow-control operation differs from its native bindings"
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
