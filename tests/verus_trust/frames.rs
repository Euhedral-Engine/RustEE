//! Check the native actors and closures that bind frame proofs to the runtime.

use super::rules::{
    method_sha, unconditional_item_start, unconditional_module_item, unconditional_private_module,
    unique_item_body, unique_item_start,
};
use super::sha256::sha256;
use super::tokens::{Token, tokens};
use super::workspace::Source;

const HEADER: &str = "b620c6348ab2d25074b17a58f287e5fd19b4478ce2457ba8172b88cf90dd0d78";
const ORIGIN: &str = "4c2408cf123e48e972f858ba089d35b5b5a45d09194806b707c8d56e019af785";
const PLACEMENT: &str = "a9be9542b1621d45b7205b1aacd5297f2f29037764b66d2eaf8d1ba1d3d01e58";
const BOX_OWNER: &str = "a4bbb42e9f4c3cf58d586c6d637ecb68a82953196d5a70bbb37bcc358939caf4";

// These native items select the type, callback and allocation used by each proof.
const OWNER_ITEMS: &[(&str, &str)] = &[
    (
        "impl Failure {",
        "d1b2beb428a2e59a87352d7baf7b8ac4a4614c6137b670984fa066ed720f464f",
    ),
    (
        "impl FrameError {",
        "5617a625cdf1c7f30ad2a04dc9d408ce40fc7e65735ac21a0dfb9ed6eaafe6bd",
    ),
    (
        "impl RawExecResult {",
        "3d9fa2406854c4f72b660a1a080aa7f2e47a9c52fe63cfee79be0f0a49dba6a0",
    ),
    (
        "impl Drop for RawExecResult {",
        "649992a24d6a8a3fb180220b0e0fb36324be46b60745cedff93bf58f749a8f71",
    ),
    (
        "pub trait Frame: Any + Send + Sized {",
        "93b0a49c5004b7706e244f68b4d5786cd3671a9f928ba19c6842777307714df7",
    ),
    (
        "struct FrameVTable {",
        "1d08b47875f859917d6943af142c1e718df294cb624a066b0b01bb3ed8d66524",
    ),
    (
        "impl FrameVTable {",
        "1ab37a70a6761023e0fd093ccf887a6546773751ca8d830bb50840e8ef17146d",
    ),
    (
        "#[repr(C)]\npub(crate) struct FrameHead {",
        "c40a166e59a1e01d0cab19bb2b57a945ceb8bfd03e0c3570ea46ec63629c9894",
    ),
    (
        "#[repr(C)]\nstruct FrameInner<F> {",
        "4513b7069ff411cbe59e27ff136b95570286dac1e6f4e94dec0f27fcb5ee40dc",
    ),
    (
        "impl FrameBox {",
        "93969d3032c48d433a44e1759ee12460ddf06645978b985b325f4b670e029237",
    ),
    (
        "impl Drop for FrameBox {",
        "9609531c6e46f02bda8fe621ff89e64de0dc6df87e418e69bd338b036e735e04",
    ),
    (
        "impl<F: Frame> TypedFrame<F> {",
        "fdd1a8166b887b7bf9fb4139c9932b27475ff44e465aca392a012877a08d605d",
    ),
    (
        "#[allow(\n    clippy::disallowed_methods,\n    reason = \"EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::execute\"\n)]\nunsafe fn execute_erased<F: Frame>(ptr: NonNull<FrameHead>) -> RawExecResult {",
        "659f6590f24c8b6e8232839b4e662fca1855cc520baf80a4bc2b86f3a3c22d31",
    ),
    (
        "#[allow(\n    clippy::disallowed_methods,\n    reason = \"EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::do_finally\"\n)]\nunsafe fn do_finally_erased<F: Frame>(ptr: NonNull<FrameHead>) {",
        "7995dc77b0e9d4ced5cc3b2cc12739e25d217d8472c8d1f9a64d5fe52d5d3c39",
    ),
    (
        "#[allow(\n    clippy::disallowed_methods,\n    reason = \"EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::do_finally_with_error\"\n)]\nunsafe fn do_finally_with_error_erased<F: Frame>(ptr: NonNull<FrameHead>, error: FrameError) {",
        "7801fb258fce4fbbcaf32a6cb12020e5a01080cb70470550b451a0d9981fd0e8",
    ),
    (
        "#[allow(\n    clippy::disallowed_methods,\n    reason = \"EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::recycle\"\n)]\nunsafe fn recycle_erased<F: Frame>(ptr: NonNull<FrameHead>) {",
        "cda5a48f1cbea090d1f2b6ef28aad3d5abcf23dacb0c6ab91dac84cc1e8f9e0f",
    ),
    (
        "unsafe fn drop_erased<F: Frame>(ptr: NonNull<FrameHead>) {",
        "feb1e777c68cbb5730812dd546ad36bbc2cf49d1828bcc4d25324d510d5ee47d",
    ),
];

// Both build modes must bind the same native atomic and proof authority.
const ORDERING_LEAVES: &[(&str, &str)] = &[
    (
        "euhedral-core/src/frames/base/header_values.rs",
        "594591252e10c55c91d72804abb75c2c414dd848cce8a5fec178a5840244552b",
    ),
    (
        "euhedral-core/src/frames/pipeline/routing.rs",
        "1639e75daa2fb30f051da806687db2c7a29329293a4de5c1ec08720677b71975",
    ),
];

const BATCH: &str = "euhedral-core/src/frames/base/batch.rs";

// The adapters bind imports, dispatch implementations, and callback effects.
const ADAPTERS: &[(&str, &str)] = &[
    (
        "array.rs",
        "26eff9fc2888ad029512a257e519c1deb68fc3525420b3b17774ecf1de7dbca7",
    ),
    (
        "collection.rs",
        "5072529e1844b2734baddb5807240dc871e4b6786c5a0478625fc5a947ce616d",
    ),
    (
        "benchmark.rs",
        "87f490dcdb9b330f1b36518d3d78d0d92eeb8915a51ab94da9b06e4328c7b59b",
    ),
    (
        "callback.rs",
        "5a5bc0dfbe41ac0c48bbe8597e344ecfe3b8a2357843cf251aba20a0e96a112e",
    ),
    (
        "once.rs",
        "3a27fa4bf736a6b80371792042c0416b5ebef4d93d022ab8208e4a4d4f702803",
    ),
    (
        "runnable.rs",
        "6dc2ac022fa587b68370effea200133264d0b67d8e75524bb42bc6fbda4198a5",
    ),
    (
        "pipeline.rs",
        "9103bb7db1de35bba01a8df06240af6c660faf51a0883b068a67e175bbe1dac9",
    ),
    (
        "step.rs",
        "167630ac181a739c645cf85eff36a1defc189af05c10a6d682b9bda7115d5cf6",
    ),
];
const ADVANCE: &str = "d745e659afae51664f05ef175991078d160034493503807077b73be1826c4f2a";

pub(super) fn allows_batch_annotation(
    path: &str,
    body: &[Token],
    start: usize,
    attribute: &str,
) -> bool {
    if path != BATCH {
        return false;
    }
    let verus_head = "verus! {";
    let head = tokens(verus_head);
    let Some(verus_start) = unconditional_item_start(body, &head) else {
        return false;
    };
    let Some(verus) = unique_item_body(body, verus_head) else {
        return false;
    };
    let verus_start = verus_start + head.len();
    let at = |scope: &[Token], offset: usize, signature: &str, prefix: &str| {
        let declaration = tokens(&format!("{prefix} #[verifier::{attribute}] {signature}"));
        unconditional_item_start(scope, &declaration)
            .is_some_and(|index| offset + index + tokens(prefix).len() == start)
    };
    match attribute {
        "exec_allows_no_decreases_clause" => at(
            verus,
            verus_start,
            "pub(super) fn execute<I: Iterator, E>(",
            "#[inline]",
        ),
        "prophetic" => {
            if at(
                verus,
                verus_start,
                "pub(super) closed spec fn valid<I: Iterator, E>(",
                "",
            ) {
                return true;
            }
            let cursor_head = "mod cursor {";
            let impl_head =
                "impl<I: Iterator, E, S: Fn(I::Item) -> Option<Result<(), E>>> Cursor<I, E, S> {";
            let Some(cursor_start) = unconditional_item_start(verus, &tokens(cursor_head)) else {
                return false;
            };
            let Some(cursor) = unique_item_body(verus, cursor_head) else {
                return false;
            };
            let Some(impl_start) = unconditional_item_start(cursor, &tokens(impl_head)) else {
                return false;
            };
            unique_item_body(cursor, impl_head).is_some_and(|implementation| {
                at(
                    implementation,
                    verus_start
                        + cursor_start
                        + tokens(cursor_head).len()
                        + impl_start
                        + tokens(impl_head).len(),
                    "pub(super) closed spec fn matches(&self, initial: &I, step: S) -> bool {",
                    "",
                )
            })
        }
        _ => false,
    }
}

fn exact_item(source: &str, head: &str, expected: &str) -> bool {
    let body = tokens(source);
    let Some(start) = unconditional_item_start(&body, &tokens(head)) else {
        return false;
    };
    let Some(implementation) = unique_item_body(&body, head) else {
        return false;
    };
    let Some(last) = implementation.last() else {
        return false;
    };
    let text = source
        .lines()
        .skip(body[start].line - 1)
        .take(last.line - body[start].line + 1)
        .collect::<Vec<_>>()
        .join("\n");
    sha256(text.as_bytes()) == expected
}

fn has_base_mount(source: &str, body: &[Token], module: &str) -> bool {
    let visibility = if module == "box_owner" {
        "pub(crate) "
    } else {
        ""
    };
    let declaration = format!("#[path = \"base/{module}.rs\"]\n{visibility}mod {module};");
    unconditional_item_start(body, &tokens(&declaration)).is_some_and(|at| {
        source
            .lines()
            .skip(body[at].line - 1)
            .take(2)
            .eq(declaration.lines())
            && unconditional_private_module(body, &declaration)
    })
}

pub(super) fn problems(sources: &[Source]) -> Vec<String> {
    let source = |path: &str| sources.iter().find(|source| source.path == path);
    let mut problems = Vec::new();
    if !source("euhedral-core/src/lib.rs").is_some_and(|source| {
        unique_item_start(
            &tokens(&source.text),
            &tokens("; #[cfg(not(verus_keep_ghost))] pub mod frames;"),
        )
        .is_some()
    }) {
        problems.push("euhedral-core/src/lib.rs:1: missing public native frame module".to_owned());
    }
    for (file, expected) in ADAPTERS {
        let path = format!("euhedral-core/src/frames/{file}");
        if !source(&path).is_some_and(|source| sha256(source.text.as_bytes()) == *expected) {
            problems.push(format!(
                "{path}:1: frame adapter differs from its reviewed native bindings"
            ));
        }
    }
    for (path, digest) in [
        ("euhedral-core/src/control_plane/placement.rs", PLACEMENT),
        ("euhedral-core/src/frames/base/box_owner.rs", BOX_OWNER),
    ] {
        if !source(path).is_some_and(|source| sha256(source.text.as_bytes()) == digest) {
            problems.push(format!(
                "{path}:1: trusted frame source differs from its reviewed effects"
            ));
        }
    }
    if !source("euhedral-core/src/verus/mod.rs").is_some_and(|source| {
        let declaration = "#[path = \"../frames/base/box_owner.rs\"]\npub(crate) mod box_owner;";
        let body = tokens(&source.text);
        unconditional_item_start(&body, &tokens(declaration)).is_some_and(|at| {
            source
                .text
                .lines()
                .skip(body[at].line - 1)
                .take(2)
                .eq(declaration.lines())
        })
    }) {
        problems.push("euhedral-core/src/verus/mod.rs:1: the trusted Box operations must load from frames/base/box_owner.rs".to_owned());
    }
    for (path, digest) in ORDERING_LEAVES {
        if !source(path).is_some_and(|source| sha256(source.text.as_bytes()) == *digest) {
            problems.push(format!(
                "{path}:1: native and proof atomic bindings differ from the reviewed source"
            ));
        }
    }
    for path in [
        "euhedral-core/src/lib.rs",
        "euhedral-core/src/frames/mod.rs",
        "euhedral-core/src/frames/pipeline.rs",
        "euhedral-core/src/verus/mod.rs",
    ] {
        if !source(path).is_some_and(|source| {
            let body = tokens(&source.text);
            !body.iter().any(|token| token.text == "macro_use")
                && !super::rules::can_introduce_module_macro(&body)
        }) {
            problems.push(format!(
                "{path}:1: frame ordering proof macros must resolve to the reviewed prelude"
            ));
        }
    }
    if !source("euhedral-core/src/lib.rs").is_some_and(|source| {
        let body = tokens(&source.text);
        let Some(root) = unique_item_start(&body, &tokens("mod verus;")) else {
            return false;
        };
        unconditional_module_item(
            &body[root..],
            "#[cfg(verus_keep_ghost)] pub mod frame_ordering {",
            "pub use crate::verus::frame_ordering_receipts::{
                SeedDraw, SwitchRead, SwitchWrite, acquire_observes_release,
            };
            pub use crate::verus::header_values::{
                _VERUS_VERIFIED_new_stopped_switch as new_stopped_switch,
                _VERUS_VERIFIED_sample_liveness as sample_liveness,
                _VERUS_VERIFIED_stop_shared as stop_shared,
            };
            pub use crate::verus::pipeline_routing::{_VERUS_VERIFIED_draw_seed as draw_seed, new_seed};
            pub use euhedral_weak_memory::thread_view::ViewSeen; }",
        )
    }) {
        problems.push("euhedral-core/src/lib.rs:1: frame_ordering must re-export the exact public proof handles".to_owned());
    }
    let frame_path = "euhedral-core/src/frames/mod.rs";
    if !source(frame_path).is_some_and(|source| {
        let body = tokens(&source.text);
        [
            "box_owner",
            "header_flags",
            "header_values",
            "ownership",
            "header",
            "error",
        ]
        .iter()
        .all(|module| has_base_mount(&source.text, &body, module))
            && [
                "pub use error::{Failure, FrameError};",
                "pub use header::FrameHeader;",
                "pub(crate) use error::RawExecResult;",
                "pub(crate) use header::PlacementMark;",
                "pub(crate) use header_values::decode_origin;",
                "use header::randomized_hash;",
                "pub(crate) use ownership::{discard, dispatch_owner, on_error};",
            ]
            .iter()
            .all(|binding| unconditional_item_start(&body, &tokens(binding)).is_some())
    }) {
        problems.push(format!("{frame_path}:1: frame ownership and header modules must be loaded by the native runtime"));
    }
    let error_path = "euhedral-core/src/frames/base/error.rs";
    if !source(error_path).is_some_and(|source| {
        unconditional_item_start(
            &tokens(&source.text),
            &tokens("use super::{box_owner, ownership};"),
        )
        .is_some()
    }) {
        problems.push(format!(
            "{error_path}:1: result operations must bind the audited Box and ownership modules"
        ));
    }
    for (head, digest) in OWNER_ITEMS {
        let path = match *head {
            "impl Failure {"
            | "impl FrameError {"
            | "impl RawExecResult {"
            | "impl Drop for RawExecResult {" => error_path,
            _ => frame_path,
        };
        if !source(path).is_some_and(|source| exact_item(&source.text, head, digest)) {
            problems.push(format!(
                "{path}:1: native owner dispatch differs from reviewed item `{head}`"
            ));
        }
    }
    let task_path = "euhedral-core/src/frames/runnable/task.rs";
    if !source(task_path).is_some_and(|source| {
        super::rules::required_effects(
            &tokens(&source.text),
            &[("run", "task();")],
            "runnable task",
        )
        .is_empty()
    }) {
        problems.push(format!(
            "{task_path}:1: the shared task must invoke the supplied action once"
        ));
    }
    let owner_path = "euhedral-core/src/frames/base/ownership.rs";
    if !source(owner_path).is_some_and(|source| {
        exact_item(
            &source.text,
            "#[verus_verify]
#[inline(always)]
#[verus_spec(owner =>
    with Tracked(custody): Tracked<BoxOwner<T>>
    requires
        custody.is_init(),
        custody.ptr() == pointer,
        pointer.addr() != 0,
        pointer.addr() != CANCELLED_ADDRESS,
    ensures *owner == custody.value(),
)]
pub(super) unsafe fn recover_failure<T>(pointer: *mut T) -> Box<T> {",
            "2f42317610ec9161523e78d12bf8fb8d498ea0b904e73b0eab1c64f760b7b54e",
        )
    }) {
        problems.push(format!(
            "{owner_path}:1: failure recovery must consume the exact live allocation permission"
        ));
    }
    let header_path = "euhedral-core/src/frames/base/header.rs";
    if !source(header_path).is_some_and(|source| {
        let body = tokens(&source.text);
        unconditional_item_start(&body, &tokens("use euhedral_hashing::hasher_api;")).is_some()
            && unconditional_item_start(&body, &tokens("use super::{header_flags, header_values};"))
                .is_some()
            && [
                ("impl FrameHeader {", HEADER),
                ("impl CompactOrigin {", ORIGIN),
            ]
            .iter()
            .all(|(head, digest)| exact_item(&source.text, head, digest))
            && unconditional_module_item(
                &tokens(&source.text),
                "pub(super) fn randomized_hash(id_hash: u64, seed: u64) -> u64 {",
                "header_values::route_with_mix(id_hash, hasher_api::mix_with_zero_check(seed)) }",
            )
    }) {
        problems.push(format!(
            "{header_path}:1: header must forward original placement, switch and routing inputs"
        ));
    }
    if !source(header_path).is_some_and(|header| {
        let body = tokens(&header.text);
        unconditional_module_item(
            &body,
            "impl PlacementMark {",
            "pub(crate) const NO_CPU: u16 = header_values::NO_CPU; }",
        ) && unconditional_item_start(&body, &tokens("use crate::flow_control::RoutingPolicy;")).is_some()
            && source("euhedral-core/src/frames/base/header_flags.rs").is_some_and(|flags| {
                let flags = tokens(&flags.text);
                unconditional_item_start(&flags, &tokens("use crate::flow_control::RoutingPolicy;")).is_some()
                    && unconditional_item_start(&flags, &tokens("verus! {")).is_some()
                    && unique_item_body(&flags, "verus! {").is_some_and(|block| {
                        unconditional_module_item(
                            &block[..block.len() - 1],
                            "#[inline] pub(super) const fn routing_policy_from_bits(bits: u8) -> (policy: RoutingPolicy)
                            ensures policy.spec_level() == match bits & POLICY_MASK { 1 => 1nat, 2 => 2nat, _ => 0nat }, {",
                            "match bits & POLICY_MASK {
                                1 => RoutingPolicy::SocketLocal,
                                2 => RoutingPolicy::CacheLocal,
                                _ => RoutingPolicy::Anywhere,
                            } }",
                        )
                    })
            })
    }) {
        problems.push(format!(
            "{header_path}:1: header adapters must use the verified origin sentinel and decode routing levels"
        ));
    }
    let policy_path = "euhedral-core/src/flow_control/mod.rs";
    if !source(policy_path)
        .is_some_and(|source| super::flow_control::routing_levels(&tokens(&source.text)))
    {
        problems.push(format!(
            "{policy_path}:1: routing levels must encode the three verified header policy values"
        ));
    }
    if !source("euhedral-hashing/src/hasher_api.rs").is_some_and(|source| {
        let body = tokens(&source.text);
        unconditional_item_start(
            &body,
            &tokens("pub use crate::primitives::{BASE_SEED, BASE_SEED32, combine};"),
        )
        .is_some()
            && unconditional_module_item(
                &body,
                "#[inline] pub fn mix_with_zero_check(hash: u64) -> u64 {",
                "match mix(hash) { 0 => BASE_SEED, mixed => mixed, } }",
            )
    }) || !source("euhedral-hashing/src/primitives.rs").is_some_and(|source| {
        unconditional_item_start(
            &tokens(&source.text),
            &tokens("pub const BASE_SEED: u64 = 0x9e37_79b9_7f4a_7c15;"),
        )
        .is_some()
    }) {
        problems.push("euhedral-hashing:1: frame routing requires a nonzero hash mix".to_owned());
    }
    if !source("euhedral-core/src/frames/mod.rs").is_some_and(|source| {
        let body = tokens(&source.text);
        ADAPTERS.iter().all(|(file, _)| {
            let module = file.trim_end_matches(".rs");
            unconditional_item_start(&body, &tokens(&format!("pub mod {module};"))).is_some()
        })
            && unconditional_item_start(&body, &tokens("pub mod dummy;")).is_some()
            && has_base_mount(&source.text, &body, "batch")
            && unconditional_module_item(
                &body,
                "#[allow(clippy::disallowed_methods, reason = \"EXECUTOR-LIFECYCLE: batch Frame::execute helper for ArrayFrame and CollectionFrame\")] fn execute_all<'a>(frames: impl IntoIterator<Item = &'a mut FrameBox>) -> Result<(), FrameError> {",
                "batch::execute(frames.into_iter(), |frame| { batch::execute_live(frame, |frame| FrameBox::is_alive(frame), FrameBox::execute) }).0 }",
            )
    }) {
        problems.push("euhedral-core/src/frames/mod.rs:1: execute_all must dispatch live frames through batch".to_owned());
    }
    if !source(BATCH).is_some_and(|source| {
        method_sha(
            &source.text.lines().collect::<Vec<_>>(),
            &tokens(&source.text),
            "advance",
            Some(","),
        )
        .as_deref()
            == Some(ADVANCE)
    }) {
        problems.push(format!(
            "{BATCH}:1: Cursor::advance must take one next and at most one step"
        ));
    }
    problems
}

#[test]
fn native_frame_bindings_reject_missing_or_redirected_calls() {
    let (_, _, mut sources) = super::read_workspace();
    assert!(problems(&sources).is_empty(), "{:?}", problems(&sources));
    for (file, before, after) in [
        ("base/error.rs", "matches!(self, Self::Cancelled)", "true"),
        ("mod.rs", "base/box_owner.rs", "base/alternate.rs"),
        (
            "mod.rs",
            "pub(crate) use ownership::{discard, dispatch_owner, on_error};",
            "pub(crate) use other::{discard, dispatch_owner, on_error};",
        ),
        (
            "runnable.rs",
            "pub(crate) use task::run as invoke;",
            "pub(crate) use other::run as invoke;",
        ),
        ("runnable/task.rs", "    task();", "    drop(task);"),
        ("mod.rs", "pub mod benchmark;", "pub mod alternate;"),
        (
            "mod.rs",
            "use header::randomized_hash;",
            "use alternate::randomized_hash;",
        ),
        (
            "mod.rs",
            "pub(crate) use header::PlacementMark;",
            "pub(crate) use alternate::PlacementMark;",
        ),
        (
            "mod.rs",
            "pub(crate) use error::RawExecResult;",
            "pub(crate) use alternate::RawExecResult;",
        ),
        (
            "mod.rs",
            "pub use header::FrameHeader;",
            "pub use alternate::FrameHeader;",
        ),
        (
            "mod.rs",
            "pub use error::{Failure, FrameError};",
            "pub use alternate::{Failure, FrameError};",
        ),
        (
            "base/header.rs",
            "use super::{header_flags, header_values};",
            "use super::{header_flags, alternate as header_values};",
        ),
        (
            "base/error.rs",
            "use super::{box_owner, ownership};",
            "use super::{box_owner, alternate as ownership};",
        ),
        (
            "base/header.rs",
            "hasher_api::mix_with_zero_check(seed)",
            "hasher_api::mix(seed)",
        ),
        (
            "base/header.rs",
            "mark.owner_policy.level(),",
            "policy.level(),",
        ),
        ("base/header.rs", "origin(owner_cpu)", "origin(0)"),
        (
            "base/box_owner.rs",
            "Box::into_raw(owner)",
            "Box::into_raw(Box::new(*owner))",
        ),
        (
            "base/box_owner.rs",
            "Box::from_raw(pointer)",
            "Box::from_raw(pointer.add(1))",
        ),
        ("mod.rs", "TypeId::of::<F>()", "TypeId::of::<DummyFrame>()"),
        (
            "mod.rs",
            "self.vtable().type_id == TypeId::of::<F>()",
            "true",
        ),
        (
            "mod.rs",
            "ownership::select_owner(self, matches)",
            "ownership::select_owner(self, true)",
        ),
        (
            "mod.rs",
            "F::do_finally_with_error(frame, error);",
            "F::do_finally_with_error(frame, FrameError::Cancelled);",
        ),
        (
            "mod.rs",
            "ownership::Terminal::Recycle",
            "ownership::Terminal::Finally",
        ),
        (
            "mod.rs",
            "ownership::dispatch_owner(frame, Self::recycle);",
            "drop(frame);",
        ),
        (
            "base/error.rs",
            "ownership::drop_failure(self.0,",
            "ownership::drop_failure(Self::CANCELLED,",
        ),
        (
            "base/error.rs",
            "ownership::decode_result(raw, Self::decode_error)",
            "ownership::decode_result(Self::OK, Self::decode_error)",
        ),
        (
            "mod.rs",
            "pub fn into_box(self) -> FrameBox {",
            "pub fn replaced_box(self) -> FrameBox {",
        ),
        (
            "mod.rs",
            "ownership::success()",
            "Err(FrameError::Cancelled)",
        ),
        (
            "mod.rs",
            "ownership::success()",
            "*_header = FrameHeader::new(0); ownership::success()",
        ),
        (
            "mod.rs",
            "ownership::success()",
            "*self = unsafe { std::mem::zeroed() }; ownership::success()",
        ),
        (
            "mod.rs",
            "ownership::dispatch_with_discarded_error(frame, error, Self::recycle);",
            "ownership::dispatch_with_discarded_error(frame, error, Self::do_finally);",
        ),
        (
            "mod.rs",
            "ownership::dispatch_owner(frame, Self::recycle);",
            "ownership::dispatch_owner(frame, Self::do_finally);",
        ),
        (
            "mod.rs",
            "ownership::discard(frame);",
            "std::mem::forget(frame);",
        ),
        ("base/ownership.rs", "    dispatch(owner)", "    panic!()"),
        ("base/ownership.rs", "handle(error);", "drop(error);"),
        (
            "base/ownership.rs",
            "    let _ = value;",
            "    core::mem::forget(value);",
        ),
        (
            "base/ownership.rs",
            "    let _ = error;",
            "    drop(error);",
        ),
        (
            "base/header.rs",
            "header_values::sample_liveness(self.kill_switch.as_deref())",
            "header_values::sample_liveness(None)",
        ),
        (
            "base/header.rs",
            "Arc::new(header_values::new_stopped_switch())",
            "Arc::new(AtomicBool::new(true))",
        ),
        (
            "base/header.rs",
            "header_values::stop_shared(self.kill_switch.as_deref());",
            "header_values::stop_shared(None);",
        ),
        (
            "pipeline.rs",
            "draw_seed(&create_seeds, span)",
            "draw_seed(&replace_seeds, span)",
        ),
        (
            "base/header_values.rs",
            "load_bool(switch, Ordering::Acquire)",
            "load_bool(switch, Ordering::Relaxed)",
        ),
        (
            "base/header_values.rs",
            "store_bool(switch, true, Ordering::Release)",
            "store_bool(switch, false, Ordering::Relaxed)",
        ),
        (
            "pipeline/routing.rs",
            "seeds.load(Ordering::Relaxed,",
            "seeds.load(Ordering::Acquire,",
        ),
        (
            "pipeline/routing.rs",
            "seeds.store(inserted, Ordering::Relaxed,",
            "seeds.store(seed, Ordering::Relaxed,",
        ),
        ("array.rs", "execute_all(self.frames.iter_mut())", "Ok(())"),
        (
            "collection.rs",
            "execute_all(&mut self.frames)",
            "execute_all(&mut [])",
        ),
        ("mod.rs", "FrameBox::execute)", "|_| Ok(()))"),
        ("mod.rs", "FrameBox::is_alive(frame)", "frame.is_alive()"),
        (
            "mod.rs",
            "pub mod array;",
            "#[path = \"copy.rs\"] pub mod array;",
        ),
        ("mod.rs", "pub mod collection;", ""),
        ("pipeline.rs", "report(", "discard("),
        ("step.rs", "retire(", "drop("),
        (
            "step.rs",
            "ownership::on_error as settle_offer",
            "other::on_error as settle_offer",
        ),
        (
            "base/batch.rs",
            "let next = self.iter.next();",
            "self.iter.next(); let next = self.iter.next();",
        ),
        (
            "base/batch.rs",
            "let result = (self.step)(frame);",
            "(self.step)(frame); let result = (self.step)(frame);",
        ),
        (
            "base/batch.rs",
            "let next = self.iter.next();",
            "let next = None;",
        ),
    ] {
        let path = format!("euhedral-core/src/frames/{file}");
        let target = sources
            .iter_mut()
            .find(|source| source.path == path)
            .unwrap();
        assert!(target.text.contains(before), "{path}: {before}");
        let altered = target.text.replace(before, after);
        let saved = std::mem::replace(&mut target.text, altered);
        let issues = if matches!(
            file,
            "base/ownership.rs" | "base/header_values.rs" | "pipeline/routing.rs"
        ) {
            let altered = sources.iter().find(|source| source.path == path).unwrap();
            !super::rules::cleanup_effect_problems(&path, &tokens(&altered.text)).is_empty()
        } else {
            !problems(&sources).is_empty()
        };
        assert!(issues, "{path}: {before}");
        sources
            .iter_mut()
            .find(|source| source.path == path)
            .unwrap()
            .text = saved;
    }
}

#[test]
fn failure_recovery_preserves_the_owned_value() {
    let (_, _, mut sources) = super::read_workspace();
    let path = "euhedral-core/src/frames/base/ownership.rs";
    let source = sources
        .iter_mut()
        .find(|source| source.path == path)
        .unwrap();
    let guarantee = "ensures *owner == custody.value(),";
    assert_eq!(source.text.matches(guarantee).count(), 1);
    source.text = source.text.replace(guarantee, "ensures true,");
    assert!(problems(&sources).iter().any(|problem| {
        problem
            == &format!(
                "{path}:1: failure recovery must consume the exact live allocation permission"
            )
    }));
}

#[test]
fn frame_batch_annotations_belong_only_to_the_original_declarations() {
    let (_, _, sources) = super::read_workspace();
    let batch = &sources
        .iter()
        .find(|source| source.path == BATCH)
        .unwrap()
        .text;
    for (attribute, replacement) in [
        (
            "exec_allows_no_decreases_clause",
            ("fn execute<I:", "fn bypass<I:"),
        ),
        ("prophetic", ("spec fn valid<I:", "spec fn bypass<I:")),
        (
            "prophetic",
            ("spec fn matches(&self", "spec fn bypass(&self"),
        ),
    ] {
        let (before, after) = replacement;
        assert!(batch.contains(before));
        let changed = batch.replace(before, after);
        let issues = super::rules::proven_problems(BATCH, &tokens(&changed), false, true, None);
        assert!(issues.iter().any(|(_, issue)| issue.contains(attribute)));
    }
}

#[test]
fn header_inputs_reject_divergent_sentinels_and_policy_levels() {
    let (_, _, mut sources) = super::read_workspace();
    for (path, before, after, diagnostic) in [
        (
            "euhedral-core/src/frames/base/header.rs",
            "const NO_CPU: u16 = header_values::NO_CPU;",
            "const NO_CPU: u16 = u16::MAX - 1;",
            "verified origin sentinel",
        ),
        (
            "euhedral-core/src/frames/base/header_flags.rs",
            "1 => RoutingPolicy::SocketLocal,",
            "1 => RoutingPolicy::CacheLocal,",
            "decode routing levels",
        ),
        (
            "euhedral-core/src/flow_control/mod.rs",
            "Self::CacheLocal => 2,",
            "Self::CacheLocal => 4,",
            "three verified header policy values",
        ),
    ] {
        let index = sources
            .iter()
            .position(|source| source.path == path)
            .unwrap();
        let original = sources[index].text.clone();
        assert!(original.contains(before), "{path}: {before}");
        sources[index].text = original.replace(before, after);
        assert!(
            problems(&sources)
                .iter()
                .any(|problem| problem.contains(diagnostic))
        );
        sources[index].text = original;
    }
    assert!(problems(&sources).is_empty());
}

#[test]
fn frame_ordering_rejects_redirected_bindings_and_private_exports() {
    let (_, _, mut sources) = super::read_workspace();
    assert!(problems(&sources).is_empty(), "{:?}", problems(&sources));
    for (path, before, after, diagnostic) in [
        (
            "euhedral-core/src/frames/base/header_values.rs",
            "std_bool::{AtomicBool, load_bool, new_bool, store_bool}",
            "std_bool::{AtomicBool, other_load as load_bool, new_bool, store_bool}",
            "native and proof atomic bindings",
        ),
        (
            "euhedral-core/src/frames/base/header_values.rs",
            "_VERUS_VERIFIED_load_bool,",
            "_VERUS_VERIFIED_other_load as _VERUS_VERIFIED_load_bool,",
            "native and proof atomic bindings",
        ),
        (
            "euhedral-core/src/frames/pipeline/routing.rs",
            "AtomicPointsTo, PAtomicWeakU64",
            "AtomicPointsTo, PAtomicWeakUsize as PAtomicWeakU64",
            "native and proof atomic bindings",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub mod pipeline;",
            "macro_rules! verus_exec_expr { ($($t:tt)*) => { panic!() }; } pub mod pipeline;",
            "proof macros must resolve",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub mod pipeline;",
            "macro_rules! proof_decl { ($($t:tt)*) => {}; } pub mod pipeline;",
            "proof macros must resolve",
        ),
        (
            "euhedral-core/src/lib.rs",
            "pub mod frames;",
            "macro_rules! proof_with { ($($t:tt)*) => {}; } pub mod frames;",
            "proof macros must resolve",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub mod pipeline;",
            "macro_rules! define { ($name:ident) => { macro_rules! $name { () => { panic!() }; } }; }
             define!(verus_exec_expr); pub mod pipeline;",
            "proof macros must resolve",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub mod pipeline;",
            "crate::macros::define!(verus_exec_expr); pub mod pipeline;",
            "proof macros must resolve",
        ),
        (
            "euhedral-core/src/frames/mod.rs",
            "pub mod pipeline;",
            "#[macro_use] pub mod pipeline;",
            "proof macros must resolve",
        ),
        (
            "euhedral-core/src/lib.rs",
            "pub mod frame_ordering {",
            "pub(crate) mod frame_ordering {",
            "exact public proof handles",
        ),
        (
            "euhedral-core/src/lib.rs",
            "_VERUS_VERIFIED_draw_seed as draw_seed",
            "_VERUS_VERIFIED_other_seed as draw_seed",
            "exact public proof handles",
        ),
    ] {
        let index = sources
            .iter()
            .position(|source| source.path == path)
            .unwrap();
        let original = sources[index].text.clone();
        assert!(original.contains(before), "{path}: {before}");
        sources[index].text = original.replace(before, after);
        assert!(
            problems(&sources)
                .iter()
                .any(|problem| problem.contains(diagnostic))
        );
        sources[index].text = original;
    }
}
