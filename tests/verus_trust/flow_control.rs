//! Guard the flow-control module mounts and native receiver adapter.

use super::Source;
use super::rules::{unconditional_item_start, unique_item_body, unique_item_start};
use super::tokens::{Token, tokens};

const MODULE: &str = "euhedral-core/src/flow_control/mod.rs";
const RECEIVER: &str = "euhedral-core/src/flow_control/hot_receiver.rs";
const SCHEDULE: &str = "euhedral-core/src/flow_control/upstream_schedule.rs";
const QUEUE: &str = "euhedral-core/src/flow_control/upstream_queue.rs";
const NATIVE_SCHEDULE: &[&str] = &["use crate::utils::math::unsigned_multiply_high;"];
const NATIVE_QUEUE_CALLS: &[(&str, &str)] = &[
    (
        "reclassify",
        "self.nonproductive_count =
        reclassified_count(self.nonproductive_count, entry.productive, productive);
        entry.productive = productive;",
    ),
    (
        "hold_for_request",
        "if let Some(previous) = hold_for_request(
        &mut self.pending_request, &mut self.pending_stopped, entry, stopped,
    ) { self.buffer_for_requeue(previous); }",
    ),
    (
        "flush_shuffle",
        "while self.shuffle.len() > 1 {
        self.seed = hasher_api::mix(self.seed.wrapping_add(1));
        let entry = take_shuffled(&mut self.shuffle, self.seed);
        self.offer(entry);
    }",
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
        "upstream_schedule::scale_acquire_contention(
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
            r#"#[path = "upstream_schedule.rs"] mod upstream_schedule;"#,
            "use upstream_schedule::{
                hold_for_request, pull_bucket, pull_outcome, reclassified_count, take_bucket, take_shuffled,
            };",
            "let (pulled, hold, productive) = pull_outcome(
                result, stopped, was_productive, result == Some(0) && !stopped && observing.pushed(),
            ); *hold_for_request = hold; (pulled, productive)",
            "let (request, remaining) = take_bucket(limit, bucket);
            limit = remaining;
            total += Acquired::new(self, entry, claim).service(pull.as_mut(), request);",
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
    problems
}
