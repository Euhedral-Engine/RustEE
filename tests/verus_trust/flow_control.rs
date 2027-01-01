//! Guard flow-control mounts and the native adapters that call verified operations.

use super::Source;
use super::rules::{unconditional_item_start, unique_item_body, unique_item_start};
use super::tokens::{Token, tokens};

const MODULE: &str = "euhedral-core/src/flow_control/mod.rs";
const RECEIVER: &str = "euhedral-core/src/flow_control/hot_receiver.rs";
const SCHEDULE: &str = "euhedral-core/src/flow_control/upstream_schedule.rs";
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
// These native adapters own the callbacks, control flow and argument binding.
const NATIVE_BINDINGS: &[(&str, &str)] = &[
    (
        "euhedral-core/src/flow_control/edge.rs",
        "89c968351cab7d0eecb604f6961c6edd3251cc70decab2629cd4637991ae8799",
    ),
    (
        "euhedral-core/src/flow_control/hot_source.rs",
        "211c72bafefe7dbf917623664ea81e524419cd8286fe047f8607b5ebeee7b45f",
    ),
    (
        "euhedral-core/src/flow_control/registry.rs",
        "acb75ebc5d283da2c2b1e5ece457fb78e72d18349b8fe13fe9225f8093fe47b0",
    ),
    (
        "euhedral-core/src/flow_control/upstream_queue.rs",
        "d237f9384ec10b9f013e5b3f32cfda723017d263a7d8dd858154c700c1c7beb6",
    ),
    (
        "euhedral-core/src/flow_control/vertex.rs",
        "1a952f821f8e2871b0b3dba921dc3114529c175a73b1199f30cb053ba22968df",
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

pub(super) fn allows_service_run_invariant(path: &str, body: &[Token], start: usize) -> bool {
    if path != "euhedral-core/src/flow_control/upstream_handoff.rs" {
        return false;
    }
    let expected = tokens(
        r##"#[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ready(),
                origin.handles.session() == old(self).handles.session(),
                origin.shuffle@ == old(self).shuffle@,
            origin.pending_stopped == old(self).pending_stopped,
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
            trace.len() == 0 ==> *self == origin,
            trace.len() > 0 ==> trace[0].before == origin && trace.last().after == *self,
            offers.len() == trace.len(),
            forall|i: int| 0 <= i < trace.len() ==>
                #[trigger] trace[i].valid(pulling) && trace[i].authenticated(offers[i]),
            forall|i: int| 0 < i < trace.len() ==> (#[trigger] trace[i]).before == trace[i - 1].after,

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
    if path != "euhedral-core/src/flow_control/registry_workers.rs" {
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
    if path != "euhedral-core/src/flow_control/registry_workers.rs" {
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
    path == "euhedral-core/src/flow_control/upstream_handoff.rs"
        && unique_item_start(
            body,
            &tokens(
                r##"#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[allow(
        clippy::collapsible_if,
        reason = "Verus checks the pending take without a let chain"
    )]
    pub(super) fn run(
        &mut self,
        hooks: &mut impl ServiceHooks<H>,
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
                .any(|item| unconditional_item_start(&body, &native_item(item)).is_none())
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
                "mod claim;",
                "mod edge_flag;",
                "mod edge_slot;",
                "mod handoff;",
                "mod identity;",
                "mod registry_owner;",
                "mod registry_workers;",
                "mod upstream_handoff;",
                "mod upstream_schedule;",
                r#"#[path = "vertex/operations.rs"] mod vertex_operations;"#,
                "mod view_storage;",
                "mod wake;",
                "mod routing_policy;",
                "pub use routing_policy::RoutingPolicy;",
            ]
            .iter()
            .all(|item| unconditional_item_start(&body, &tokens(item)).is_some())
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
            .all(|item| unconditional_item_start(&body, &tokens(item)).is_some())
        })
    {
        problems.push(format!(
            "{math}:1: multiply-high must re-export the verified function"
        ));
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
