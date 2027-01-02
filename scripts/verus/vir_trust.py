#!/usr/bin/env python3
"""Compare release VIR records with proven source definitions and check trust uses (docs/verus/trust-checks.md).

`cargo verus focus --locked -p <package> -- --log vir --log-dir <dir>/<crate>` verifies one crate and writes its VIR,
its code after macro expansion and name resolution as Verus checks it, to `<dir>/<crate>/crate.vir` (Verus names the
file `crate.vir` whatever the crate, so each crate gets its own directory). The proven files are those each crate's
`verus-files.toml` lists (the labels; `tests/verus_trust.rs` checks the lists match them). In the
module of a proven file this fails on each use of a construct that makes Verus take something unchecked:

- `external_body`: a function whose body Verus does not check (an `axiom fn` too);
- `fn_specification` and `type_specification`: an `external_fn_specification` or `assume_specification`, and an
  `external_type_specification`;
- `assume` and `assume_new`: an `assume` or `admit`, or a call of `Tracked::assume_new` or `Ghost::assume_new` (Verus's
  own `HasResolved` assumptions about values moved out of, including guarded enum-field resolutions, are not counted);
- `external_fn`: a function Verus compiles and does not verify, such as glue written outside `verus!`.

An ordinary or mounted verification stub requires its own unique Exec or Proof twin. Machine-generated methods
need a recognized invocation and expansion. A crate with proven files or a workspace member whose manifest sets
`[package.metadata.verus] verify = true` must supply its own log with an Exec or Proof body from a proven file.
The log records representation, while check_verified.py checks aggregate solver results.

Usage: vir_trust.py <log dir> [weak|structures|core]. A single root also requires its verification log.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
import pathlib
import posixpath
import re
import sys
import tomllib


# Scripts also run under python -I, which omits their directory from sys.path.
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from macro_bindings import crate_externs, source_macro_calls  # noqa: E402
import check_verified  # noqa: E402
from source_functions import source_functions
from source_modules import IDENTIFIER, modules_of  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
ROOTS = {"weak": "euhedral_weak_memory", "structures": "euhedral_data_structures", "core": "euhedral_core"}
FILE_LIST = "verus-files.toml"
PROOF_CLIENTS = "tests/unit/"
CORE = "euhedral-core"
VSTD_VERSION = tomllib.loads((ROOT / CORE / "Cargo.toml").read_text())["dependencies"]["vstd"].removeprefix("=")
VSTD_CMP = f"vstd-{VSTD_VERSION}/std_specs/cmp.rs"
INGEST_CLIENTS = PROOF_CLIENTS + "ingest/"
FRAME_BATCH = "src/frames/base/batch.rs"
FRAME_CLIENTS = {
    "src/frames/verus/header.rs": "header_proof",
    "src/frames/verus/ownership.rs": "frame_ownership_client",
    "src/frames/verus/ordering_client.rs": "frame_ordering_client",
    "src/frames/verus/defaults.rs": "frame_defaults",
}
FRAME_MODULES = {
    FRAME_BATCH: "frame_batch",
    "src/frames/base/header_flags.rs": "header_flags",
    "src/frames/base/header_values.rs": "header_values",
    "src/frames/base/ownership.rs": "frame_ownership",
    "src/frames/verus/ordering.rs": "frame_ordering_receipts",
    "src/frames/benchmark/routing.rs": "benchmark_routing",
    "src/frames/callback/result.rs": "callback_result",
    "src/frames/once/continuation.rs": "once_continuation",
    "src/frames/pipeline/payload.rs": "pipeline_payload",
    "src/frames/pipeline/report.rs": "pipeline_report",
    "src/frames/pipeline/routing.rs": "pipeline_routing",
    "src/frames/pipeline/transition.rs": "pipeline_transition",
    "src/frames/runnable/task.rs": "runnable_task",
    "src/frames/step/terminal.rs": "step_terminal",
    "src/frames/step/transfer.rs": "step_transfer",
}
GENERIC_MODULES = {
    "src/generics/base/batch.rs": "generic_batch",
    "src/generics/base/defaults.rs": "generic_defaults",
    "src/generics/base/execution.rs": "generic_execution",
    "src/generics/downstream_slot/publication.rs": "downstream_publication",
    "src/generics/downstream_slot/verus/order.rs": "downstream_publication::order",
    "src/generics/drain_count/state.rs": "drain_state",
    "src/generics/drain_count/verus/history.rs": "drain_state::history",
    "src/generics/key_slot/home.rs": "key_home",
    "src/generics/key_slot/pacing.rs": "key_pacing",
    "src/generics/source_cell/claim.rs": "source_claim",
    "src/generics/verus/executor.rs": "generic_executor_client",
    "src/generics/verus/interfaces.rs": "generic_interfaces_client",
}
INGEST_PROOFS = {
    "src/ingest/verus/array.rs": "ingest_array",
    "src/ingest/verus/dead_letter.rs": "ingest_dead_letter",
    "src/ingest/verus/queue.rs": "ingest_queue",
    "src/ingest/verus/single_use.rs": "ingest_single_use",
    "src/ingest/pipeline_runner/verus/chain.rs": "pipeline_chain",
}
UTILITY_MODULES = {
    "src/utils/average_flow.rs": "average_flow",
    "src/utils/calibration/run.rs": "calibration",
    "src/utils/flow_context/mod.rs": "flow_context",
    "src/utils/flow_context/verus/permissions.rs": "flow_context::permissions",
    "src/utils/flow_recorder/mod.rs": "flow_recorder",
    "src/utils/flow_recorder/verus/state.rs": "flow_recorder::state",
    "src/utils/random/splitmix.rs": "random",
    "src/utils/spin_wait.rs": "spin_wait",
    "src/utils/stop_watch.rs": "stop_watch",
    "src/utils/task_pool/gate.rs": "task_pool::gate",
    "src/utils/task_pool/protocol.rs": "task_pool",
    "src/utils/task_pool/signals.rs": "task_pool::signals",
    "src/utils/task_pool/verus/dispatch.rs": "task_pool::dispatch",
    "src/utils/task_pool/verus/ledger.rs": "task_pool::gate::ledger",
    "src/utils/task_pool/worker.rs": "task_pool::worker",
    "src/utils/verus/measurement.rs": "measurement",
    "src/utils/verus/random.rs": "random_stream",
}
# These modules declare only specification functions or ghost data.
UTILITY_SPECS = {
    "euhedral-core/src/utils/flow_context/verus/permissions.rs",
    "euhedral-core/src/utils/flow_recorder/verus/state.rs",
    "euhedral-core/src/utils/verus/random.rs",
}
RECORDER_ADAPTERS = {
    "euhedral_core::verus::flow_recorder::arithmetic": "euhedral-core/src/utils/flow_recorder/arithmetic.rs",
    "euhedral_core::verus::flow_recorder::weight_error": "euhedral-core/src/utils/flow_recorder/weight_error.rs",
}
FLOW_MODULES = {
    "src/flow_control/placement.rs": "flow_control::placement",
    "src/flow_control/vertex/registration.rs": "flow_control::vertex_registration",
    "src/flow_control/verus/handoff_setup.rs": "flow_control::handoff::handoff_setup",
    "src/flow_control/verus/registry_broadcast.rs": "flow_control::registry_workers::broadcast",
    "src/flow_control/verus/edge_publication.rs": "flow_control::edge_slot::publication",
    "src/flow_control/upstream_schedule.rs": "flow_control::upstream_schedule",
    "src/flow_control/upstream_handoff.rs": "flow_control::upstream_handoff",
    "src/flow_control/claim.rs": "flow_control::claim",
    "src/flow_control/hot_receiver.rs": "flow_control::hot_receiver",
    "src/flow_control/mod.rs": "flow_control",
    "src/flow_control/edge_flag.rs": "flow_control::edge_flag",
    "src/flow_control/edge_slot.rs": "flow_control::edge_slot",
    "src/flow_control/handoff.rs": "flow_control::handoff",
    "src/flow_control/identity.rs": "flow_control::identity",
    "src/flow_control/registry_owner.rs": "flow_control::registry_owner",
    "src/flow_control/registry_workers.rs": "flow_control::registry_workers",
    "src/flow_control/verus/edge_order.rs": "flow_control::edge_slot::order",
    "src/flow_control/vertex/operations.rs": "flow_control::vertex_operations",
    "src/flow_control/view_storage.rs": "flow_control::view_storage",
    "src/flow_control/view_cold.rs": "flow_control::view_storage::cold",
    "src/flow_control/view_epoch.rs": "flow_control::view_storage::epoch",
    "src/flow_control/view_read.rs": "flow_control::view_storage::read",
    "src/flow_control/wake.rs": "flow_control::wake",
}
ROUTING_POLICY_MODULE = "euhedral_core::flow_control::routing_policy"
TRUSTED_FLOW_MODULES = {
    ROUTING_POLICY_MODULE: "src/flow_control/routing_policy.rs",
    "euhedral_core::flow_control::placement::cell_access": "src/flow_control/verus/placement_cell.rs",
    "euhedral_core::flow_control::view_storage::native": "src/flow_control/verus/view_native.rs",
    "euhedral_core::flow_control::edge_slot::borrow": "src/flow_control/edge_slot/borrow.rs",
}
FLOW_ADAPTER_MODULES = {
    "src/flow_control/hot_source/slot.rs": "hot_source_slot",
    "src/flow_control/hot_source/word.rs": "hot_source_word",
    "src/flow_control/verus/source_history.rs": "source_history",
    "src/utils/math/multiply_high.rs": "math::multiply_high",
}
CORE_MODULES = FLOW_MODULES | FLOW_ADAPTER_MODULES | FRAME_MODULES | FRAME_CLIENTS | GENERIC_MODULES | INGEST_PROOFS | UTILITY_MODULES
PATTERNS = (
    "external_body",
    "fn_specification",
    "type_specification",
    "assume",
    "assume_new",
    "view_new",
    "relaxed",
    "objective_impl",
    "external_fn",
)
# The patterns that make Verus take something in a proven file unchecked.
UNCHECKED = ("external_body", "fn_specification", "type_specification", "assume", "assume_new", "external_fn")
OBJECTIVE = "euhedral_weak_memory::t%objective_auto::t%Objective"
VIEW_TYPE = "euhedral_weak_memory::t%thread_view::t%ViewSeen"
ORDERING = "core::t%sync::t%atomic::t%Ordering"
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()"]|[^\s()"]+')
STUB = "_VERUS_VERIFIED_"
INFERRED_SPEC_READ = ["UnfinalizedReadKind", ":preliminary_kind", ["ReadKind", "Spec"], ":id", "18446744073709551615"]
# The pinned Verus build emits these inferred enum resolutions for frame
# moves. Fingerprints cover the whole VIR node, with expression spans erased
# and local numbers canonicalized by function binding order. Scrutinees,
# projections, inferred read IDs, types, local kinds and references must match.
# The audit requires the exact multiset per function.
CORE_ENUM_RESOLUTIONS = {
    "euhedral_core::flow_control::view_storage::cold::impl&%1::_VERUS_VERIFIED_read": (
        "6fbf9a6b3eae7013e58b5e2b255c58efb85e3b339d232e27a3d2c1e5ac874232",
    ),
    "euhedral_core::flow_control::view_storage::impl&%8::read": (
        "669b8ec898669974ee4f71bd1b64e6d057edfdbd48a178a1a36026e265012e72",
    ),
    "euhedral_core::flow_control::view_storage::impl&%17::_VERUS_VERIFIED_get": (
        "9cd159e8a6531b66a64b35000546bae9266196de2fa9dbeb8fe122a9b181434c",
    ),
    "euhedral_core::flow_control::view_storage::impl&%17::_VERUS_VERIFIED_read": (
        "e51adca7ce15dd05044ec18e2df563451d30a6008c4e7048d0cb23c6c9e1923a",
        "e51adca7ce15dd05044ec18e2df563451d30a6008c4e7048d0cb23c6c9e1923a",
    ),
    "euhedral_core::verus::frame_batch::cursor::impl&%0::advance": (
        "d734de68ce8c939b686a6a792f6f4b20fcdf6ab7114b619a3637dee70ab87ab2",
        "248fa3f9fe2ce8022c611ac431e806cb8d985f70f6da03840fa11cae409ff07c",
    ),
    "euhedral_core::verus::frame_batch::execute": (
        "44ee6802e8f6d1eb8032ce04a9dca2de62a3eded282a90decf43bc9216e8f78f",
    ),
    "euhedral_core::verus::frame_ownership::on_error": (
        "17d47253df636e41a4314606f21d513106386786997c5423f4750ab15d65fbae",
    ),
    "euhedral_core::verus::generic_batch::drain": (
        "0c8566991f3305b6a7915f983b5b2aeb1cdab9772de01ac0890e1ba87215bb92",
    ),
    "euhedral_core::verus::generic_execution::finish": (
        "fe0bec0b811535129daacd3fa7415d3fc9c919dc51b6837eb528fe7ea2d86487",
    ),
    "euhedral_core::verus::generic_execution::finish_caught": (
        "58eb3ed1ebf186a5617115909a8f11a8442b2d21762473c51721514c0b33d75f",
        "790ad5d456c7264d4b8b8eb0d3b552234abbe860eec79d11aded92a82d680ce1",
    ),
    "euhedral_core::verus::generic_execution::recover": (
        "530a34011db8dcdad58988c80faf1bf50a31dab695cc88a7bbc283a15df4b582",
        "464522d5bc8f37bd9b804e63c885bb978efc3aef1a690b2f84f29f03c3d4151a",
    ),
    "euhedral_core::verus::once_continuation::complete": (
        "97693edfc9a520482a572018403e636841ddaa59b0547d03aff25084d421c0dd",
    ),
    "euhedral_core::verus::pipeline_payload::filter_input": (
        "56aef5af537dc135bba7fb04358be75779b43f45b8207d3905c982619ae2ac00",
    ),
    "euhedral_core::verus::pipeline_payload::passed_previous": (
        "964a95f87baeb15fbd5c27edb7400e8f5f4728914292792f65b1bedb12ea1f8c",
    ),
    "euhedral_core::verus::pipeline_payload::transform": (
        "74d1ffd2b19208eaaed0137bdc983b86d40d4acd7495767e6965436a35c108a7",
        "00f34214a4dfbd0af4e65884316e78a853f8fdeb88a1b1f1cf5e19473a7354da",
        "6dadb560a6bd26a33407c04930f30c71292250a2e9aba2b32b4422a79f2406b9",
    ),
    "euhedral_core::verus::pipeline_report::report": (
        "172cbdb19271aad5f71f79876f8dedd0da34526a2632248921ec10515e85b1c4",
        "ba2746ac8e5e56d5f2ff70913c51d5f40e5a9d50e7f72588ea398a5378057c1e",
    ),
    "euhedral_core::verus::pipeline_routing::placement": (
        "3d360cfb788fe9aa930780f20fc87c5de8e536c46da1f31455f6e856ecb62715",
        "a8e4f3b5fc0c5a66c44f5c4dbe13e934ffaad00ee4506fb0ac65cb5d1e64bf74",
    ),
    "euhedral_core::verus::pipeline_routing::stage_placement": (
        "56d638f20c8944ea46c9d87930cf64f663eda778e08bdb69e48c4fd60ef7fc6b",
    ),
    "euhedral_core::verus::step_transfer::dispatch": (
        "b5167d403fd51130dbf996e0a218e66ebfe168cfbee009441ce1920c6ac0e223",
        "1a77f8f723b1d8735160ec0a1f9743b379417f39d703515047c1b2aa14d772c2",
        "89c965682bd10252ea1b63332f8e1715c75c55272a0512d0f8dae0073ed8efc7",
        "1a77f8f723b1d8735160ec0a1f9743b379417f39d703515047c1b2aa14d772c2",
        "89c965682bd10252ea1b63332f8e1715c75c55272a0512d0f8dae0073ed8efc7",
        "b5167d403fd51130dbf996e0a218e66ebfe168cfbee009441ce1920c6ac0e223",
    ),
    "euhedral_core::flow_control::hot_receiver::split_response": (
        "c509196f18521ed8df880a047befa14825a99ad12f5198b87fa58b807886dda9",
        "255a07578f251b3583f0e02188d49cab1d7976be1ef49509d5c0f9f3c8bd14f5",
    ),
    "euhedral_core::flow_control::hot_receiver::push_with": (
        "26d519d2bd9fc395b1def487fc5e3897c5a05d329d2693638f76b6088e694e0b",
        "6b46340fd3e56898631653a1d52a3c86d9486e7c0023d1e84d9539abb27f1c68",
        "6ce7fb2d27808d9d90c79bb061d83907550eca66137b056c4a488aa9421e8ce1",
    ),
    "euhedral_core::verus::spin_wait::retry": (
        "9efc4e143a3b4d7e6cb7cd57b56a6eab49ee401e36accd433facd58fe452eab1",
        "9ab43a28b7dd368dc7896762cd2a8c2f77d98c1821a6ab23e368145d13bf500d",
    ),
    "euhedral_core::flow_control::edge_flag::impl&%2::notify": (
        "953106e6e178d318a21c5108aaa4bab24db3e3111d1b8db75cda45c825d3359a",
    ),
    "euhedral_core::flow_control::edge_slot::impl&%2::attach_and_notify": (
        "ee9dac652dad0b0f791dfef3d1e9430c821fb88d4d3ccbc1f0c2f09a601a9cdc",
    ),
    "euhedral_core::flow_control::vertex_operations::apply_valid_mapping": (
        "d7a684a13506f2dca5511f0306b990e8c578d53bb9b0ccc1ca38c1b52af77d8e",
    ),
    "euhedral_core::flow_control::wake::_VERUS_VERIFIED_install_snapshot": (
        "dda69e460f7d5f1826a2d6c0475598f088402c65e4f4d98a3d5c3603db6a48bb",
    ),
    "euhedral_core::flow_control::upstream_handoff::_VERUS_VERIFIED_flush_dequeued": (
        "6c2209e3401aeed46b33f3a32a966b7dfd865f0a6f1342b2eb053c0f4212f3a0",
    ),
    "euhedral_core::flow_control::upstream_handoff::_VERUS_VERIFIED_select_for_service": (
        "6c409ae83a93bfa82f478fce6517d55cd44d7e949cdaea3e2412674ca111954e",
        "6c409ae83a93bfa82f478fce6517d55cd44d7e949cdaea3e2412674ca111954e",
        "bfbd9eb38ae20563102013fce04c92782641b740d670c5d3f13fe143a9eb40d2",
        "420e29883f4167f908a65bd9220e4840f5806b28ad41d85df72c52708ba76ee6",
    ),
    "euhedral_core::flow_control::upstream_handoff::impl&%3::poll": (
        "1a4300d4e1f0b4310638264045181d9a5a8f1cf4ab996f031a0bf28636adf89c",
    ),
    "euhedral_core::flow_control::upstream_handoff::impl&%7::_VERUS_VERIFIED_service_cycle": (
        "d82dccc44793a3061b24c06e174938e854d3873c95a6f76be414ada4468d40bc",
        "d8e0ab8c11d0769b8f321001fb74f79fdf97cf51a676b91a6ddd91b567ef560e",
        "d82dccc44793a3061b24c06e174938e854d3873c95a6f76be414ada4468d40bc",
        "d8e0ab8c11d0769b8f321001fb74f79fdf97cf51a676b91a6ddd91b567ef560e",
        "d8e0ab8c11d0769b8f321001fb74f79fdf97cf51a676b91a6ddd91b567ef560e",
        "d82dccc44793a3061b24c06e174938e854d3873c95a6f76be414ada4468d40bc",
        "d8e0ab8c11d0769b8f321001fb74f79fdf97cf51a676b91a6ddd91b567ef560e",
        "d82dccc44793a3061b24c06e174938e854d3873c95a6f76be414ada4468d40bc",
    ),
    "euhedral_core::flow_control::upstream_handoff::_VERUS_VERIFIED_return_acquired": (
        "0b94e754ff4decbd06c1cd2fa92f73f53b3ebcc67e31621cb072c09a3b37c340",
    ),
    "euhedral_core::flow_control::upstream_schedule::release_serviced": (
        "e1958b585298e6ef4620414badc93b92b4b69a1cf84f48b4c5029b9d789e4802",
    ),
    "euhedral_core::flow_control::wake::_VERUS_VERIFIED_drain_step": (
        "564d240c6f2dbafea371eeaaf4a38070e76faf1d50acc36180b5cb823f1b38e1",
        "9beace55281f3591dba6d6aa31faca5b8453430cc47d458613d3eb05d61ef09c",
    ),
    "euhedral_core::flow_control::upstream_handoff::impl&%7::_VERUS_VERIFIED_run": (
        "b3027610e91ee7a35f9fb5d5dfead06e4c62ca67c1e7ecf1e0a5d75597306cf9",
    ),
    "euhedral_core::flow_control::view_storage::impl&%6::read": (
        "669b8ec898669974ee4f71bd1b64e6d057edfdbd48a178a1a36026e265012e72",
    ),
    "euhedral_core::flow_control::view_storage::cold::impl&%1::_VERUS_VERIFIED_get": (
        "c0a9806d8ab522ac222694cfa091fbe3196a92e39e7f3145c4d4912d3e91cac7",
    ),
    "euhedral_core::flow_control::view_storage::impl&%11::_VERUS_VERIFIED_get": (
        "9cd159e8a6531b66a64b35000546bae9266196de2fa9dbeb8fe122a9b181434c",
    ),
}

# Each row pins the method's VIR impl and the origin of its enum scrutinee.
# None is a verifier-created temporary. A string is a named Rust local.
SCOPED_ENUM_MOVES = {
    "euhedral_core::verus::task_pool": {
        "execute_or_run": (("result_value", "result"),),
        "impl&%5::_VERUS_VERIFIED_poll_claimed": (("option_value", "task"),),
    },
    "euhedral_core::verus::task_pool::worker": {
        "impl&%3::_VERUS_VERIFIED_step": (("poll_task", "outcome"), ("reader_guard", "guard")),
    },
    "euhedral_data_structures::sync::completion_hook::registration": {
        "impl&%2::register_call": (("hook_claim", "decision"),),
        "begin": (("slot_claim", "claim"),),
        "finish": (("slot_claim", "claim"),),
        "prepare_fire": (("slot_claim", "claim"),),
        "finish_registration": (("registration_refusal", "outcome"),),
    },
    "euhedral_data_structures::pool::banked_lifo::trusted::chain": {
        "impl&%5::apply": (("chain_push", "edit"), ("chain_pop", "edit")),
        "impl&%4::lost": (("chain_push", "edit"), ("chain_pop", "edit")),
    },
    "euhedral_data_structures::pool::banked_lifo::banks": {
        "impl&%1::_VERUS_VERIFIED_guard_current": (("bank_reader", "attempt"),),
        "impl&%1::_VERUS_VERIFIED_pop_tagged": (("guarded_head", "current"),),
    },
    "euhedral_data_structures::pool::object": {
        "impl&%7::_VERUS_VERIFIED_take": (("option_value", None),),
        "impl&%7::_VERUS_VERIFIED_get_or_create": (("option_value", "item"),),
        "impl&%8::_VERUS_VERIFIED_get_or_create": (("option_value", "item"),),
        "impl&%9::_VERUS_VERIFIED_take_with_reset": (("option_box", "item"),),
        "impl&%9::_VERUS_VERIFIED_get_or_create_with_reset": (("option_box", "item"),),
        "impl&%10::_VERUS_VERIFIED_take_with_reset": (("option_box", "item"),),
        "impl&%10::_VERUS_VERIFIED_get_or_create_with_reset": (("option_box", "item"),),
    },
    "euhedral_data_structures::pool::pooled": {
        "impl&%3::_VERUS_VERIFIED_return_on_drop": (("option_checked_box", None),),
        "impl&%3::_VERUS_VERIFIED_return_box": (("result_panic", "result"),),
    },
    "euhedral_data_structures::pool::recycler": {
        "impl&%0::_VERUS_VERIFIED_close": (("option_owner", None),),
    },
    "euhedral_data_structures::pool::return_drop": {
        "finish_return": (("result_value", "result"),),
    },
    "euhedral_data_structures::cleanup": {
        "drop_and_record": (("result_panic", "result"),),
        "discard_panic_and_record": (("result_panic", "result"),),
        "clear_remaining": (("result_panic", "result"),),
        "discard_remaining": (("result_panic", "result"),),
    },
    "euhedral_data_structures::queues::plain_queue": {
        "impl&%1::clear_items": (("result_panic", None),),
    },
}
POOL_PARAM = ["Typ", "TypParam", '"T"']
POOL_BOX = [
    "Typ", "Decorate", ["TypDecoration", "Box"],
    ["TypDecorationArg", ":allocator_typ", ["Typ", "Datatype", ["Dt", "Path", "alloc::t%alloc::t%Global"], [], []]],
    POOL_PARAM,
]
POOL_PANIC_PAYLOAD = [
    "Typ", "Datatype",
    ["Dt", "Path", "euhedral_data_structures::t%cleanup::t%native::t%PanicPayload"], [], [],
]
BANK_READER = [
    "Typ", "Datatype",
    ["Dt", "Path", "euhedral_data_structures::t%pool::t%banked_lifo::t%gate::t%BankReader"], [], [],
]
U64 = ["Typ", "Int", ["IntRange", "U", "64"]]
GUARDED_HEAD = ["Typ", "Datatype", ["Dt", "Tuple", "2"], [U64, BANK_READER], []]
GUARDED_RESULT = {
    "bank_reader": BANK_READER,
    "guarded_head": GUARDED_HEAD,
}
CHAIN_EDIT = "euhedral_data_structures::t%pool::t%banked_lifo::t%trusted::t%chain::t%ChainEdit"
LINK_MODEL = "euhedral_data_structures::t%pool::t%banked_lifo::t%trusted::t%link_model"
CHAIN_MOVES = {
    "chain_push": ('"Push"', ["Typ", "Datatype", ["Dt", "Path", LINK_MODEL + "::t%LinkOwner"], [], []]),
    "chain_pop": ('"Pop"', ["Typ", "Datatype", ["Dt", "Path", LINK_MODEL + "::t%SeenLink"], [], []]),
}
ENTRY = ["Dt", "Path", "euhedral_data_structures::t%sync::t%completion_hook::t%progress::t%Entry"]
OFFERED_ENTRY = ["Typ", "Datatype", ENTRY, [POOL_PARAM], []]
SLOT_CLAIM = [
    "Typ", "Datatype", ["Dt", "Path", "euhedral_data_structures::t%sync::t%claim_cell::t%ClaimGuard"],
    [["Typ", "Datatype", ["Dt", "Path", "core::t%option::t%Option"], [OFFERED_ENTRY], []]], [],
]
POLL_OUTCOME = "euhedral_core::t%verus::t%task_pool::t%PollOutcome"
QUEUE_ROLES = "euhedral_data_structures::t%queues::t%queue::t%role_types"
QUEUE_CHUNK = "euhedral_data_structures::t%queues::t%chunk"
TASK_READER = [
    "Typ", "Datatype", ["Dt", "Path", QUEUE_ROLES + "::t%Consumer"],
    [
        POOL_PARAM,
        ["Typ", "Datatype", ["Dt", "Path", QUEUE_ROLES + "::t%Single"], [], []],
        ["Typ", "Datatype", ["Dt", "Path", QUEUE_CHUNK + "::t%tagged_payload::t%TaggedSlot"], [POOL_PARAM], []],
    ],
    [
        ["ImplPath", "TraitImplPath", QUEUE_ROLES + "::impl&%2"],
        ["ImplPath", "TraitImplPath", QUEUE_CHUNK + "::impl&%4"],
    ],
]
SCOPED_ENUM_PAYLOAD = {
    "poll_task": ('"Task"', POOL_PARAM),
    "reader_guard": ('"Some"', [
        "Typ", "Datatype", ["Dt", "Path", "euhedral_data_structures::t%sync::t%claim_cell::t%ClaimGuard"],
        [TASK_READER], [],
    ]),
    "slot_claim": ('"Some"', SLOT_CLAIM),
    "hook_claim": ('"Held"', SLOT_CLAIM),
    "slot_callback": ('"Some"', OFFERED_ENTRY),
    "registration_refusal": ('"Err"', OFFERED_ENTRY),
    **CHAIN_MOVES,
    "bank_reader": ('"Ok"', BANK_READER),
    "guarded_head": ('"Ok"', GUARDED_HEAD),
    "option_value": ('"Some"', POOL_PARAM),
    "option_box": ('"Some"', POOL_BOX),
    "option_checked_box": ('"Some"', [
        "Typ", "Datatype",
        ["Dt", "Path", "euhedral_data_structures::t%pool::t%pooled::t%CheckedBox"], [POOL_PARAM], [],
    ]),
    "option_owner": ('"Some"', [
        "Typ", "Datatype",
        ["Dt", "Path", "euhedral_data_structures::t%pool::t%recycler::t%LiveReturnOwner"], [POOL_PARAM], [],
    ]),
    "result_value": ('"Err"', POOL_PARAM),
    "result_panic": ('"Err"', POOL_PANIC_PAYLOAD),
}
UNIT = ["Typ", "Datatype", ["Dt", "Tuple", "0"], [], []]


def parse(text):
    """The log's top-level forms as nested lists of atoms."""
    stack = [[]]
    for found in TOKEN.finditer(text):
        token = found.group(0)
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ValueError("unbalanced `)` in the VIR log")
            done = stack.pop()
            stack[-1].append(done)
        elif token == '"':
            raise ValueError(f"unterminated quoted atom at character {found.start() + 1} in the VIR log")
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError("unbalanced `(` in the VIR log")
    return stack[0]


def walk(node):
    """Every node of a form, depth first."""
    pending = [node]
    while pending:
        current = pending.pop()
        yield current
        if isinstance(current, list):
            pending.extend(reversed(current))


def field(form, key):
    """The value after `key` in a form, or None."""
    for at in range(len(form) - 1):
        if form[at] == key:
            return form[at + 1]
    return None


def module_name(path):
    """`a::t%b::t%c` as `a::b::c`."""
    return path.replace("::t%", "::")


def spanned(item, kind):
    """The `(kind ...)` form of a top-level `(@ "span" (kind ...))`, or None."""
    if isinstance(item, list) and len(item) == 3 and item[0] == "@" and isinstance(item[2], list) and item[2]:
        if item[2][0] == kind:
            return item[2]
    return None


def fun_path(form):
    """The path of a `(Fun :path p)` form, or None."""
    if isinstance(form, list) and len(form) == 3 and form[0] == "Fun" and form[1] == ":path":
        return form[2]
    return None


def view_constructors(items):
    """The paths of the functions named `new` that return a thread's view."""
    found = set()
    for item in items:
        function = spanned(item, "Function")
        if function is None:
            continue
        path = fun_path(field(function, ":name"))
        if path is None or not path.endswith("::new"):
            continue
        returned = field(function, ":outer_ret")
        if any(node == VIEW_TYPE for node in walk(returned)):
            found.add(path)
    return found


def is_resolved_enum_temporary(expr, scoped_moves=()):
    """Recognize the pinned verifier's inferred resolution of an enum payload."""
    match expr:
        case ["@@", _, [">", "Logical", ["LogicalOp", "Implies"],
                         ["@@", _, [">", "UnaryOpr", ["UnaryOpr", "IsVariant", ":datatype", datatype, ":variant", variant],
                                    scrutinee_read], ["Typ", "Bool"]],
                         ["@@", _, [">", "UnaryOpr", ["UnaryOpr", "HasResolved", resolved_type], payload_read],
                          ["Typ", "Bool"]]], ["Typ", "Bool"]]:
            pass
        case _:
            return False
    move_kinds = {move for move, _ in scoped_moves}
    guarded_result = next((GUARDED_RESULT[move] for move in move_kinds if move in GUARDED_RESULT), None)
    chain_payload = next(
        (CHAIN_MOVES[move][1] for move in move_kinds if move in CHAIN_MOVES and CHAIN_MOVES[move][0] == variant),
        None,
    )
    registration = "euhedral_data_structures::t%sync::t%completion_hook::t%registration::t%Registration"
    match datatype, variant:
        case ["Dt", "Path", name], '"Task"' if "poll_task" in move_kinds and name == POLL_OUTCOME:
            arity = 1
        case ["Dt", "Path", name], '"Held"' if "hook_claim" in move_kinds and name == registration:
            arity = 1
        case ["Dt", "Path", "core::t%option::t%Option"], '"Some"':
            arity = 1
        case ["Dt", "Path", "core::t%ops::t%control_flow::t%ControlFlow"], '"Continue"':
            arity = 2
        case ["Dt", "Path", "core::t%result::t%Result"], '"Err"' if scoped_moves:
            arity = 2
        case ["Dt", "Path", "core::t%result::t%Result"], '"Ok"' if guarded_result is not None:
            arity = 2
        case ["Dt", "Path", path], _ if path == CHAIN_EDIT and chain_payload is not None:
            arity = 0
        case _:
            return False
    # The ordinary path requires a verifier-created temporary. The scoped move path also
    # matches the named enum locals, but still requires both synthesized reads below.
    match scrutinee_read:
        case ["@@", _, [">", "ReadPlace", ["@@", _, scrutinee,
                                          ["Typ", "Datatype", enum_type, [*type_arguments], []] as scrutinee_type],
                        guard_kind], read_type]:
            match scrutinee:
                case ["Place", "Local", ["VarIdent", '"tmp"', ["VarIdentDisambiguate", "ResInfTemp", number]]]:
                    local = None
                case ["Place", "Local", ["VarIdent", name, ["VarIdentDisambiguate", "RustcId", number]]] if (
                    any(expected is not None and name == f'"{expected}"' for _, expected in scoped_moves)
                ):
                    local = name[1:-1]
                case _:
                    return False
            if not isinstance(number, str) or not re.fullmatch(r"0|[1-9][0-9]{0,19}", number):
                return False
            if enum_type != datatype or len(type_arguments) != arity or scrutinee_type != read_type:
                return False
            if variant == '"Err"' and type_arguments[0] != UNIT:
                return False
            if variant == '"Ok"' and type_arguments != [guarded_result, U64]:
                return False
            expected_payload = chain_payload if arity == 0 else type_arguments[0 if variant == '"Ok"' else -1]
            if variant == '"Held"':
                if type_arguments != [POOL_PARAM]:
                    return False
                expected_payload = SLOT_CLAIM
        case _:
            return False
    match payload_read:
        case ["@@", _, [">", "ReadPlace", ["@@", _, ["Place", "Field", field_op, ["@@", _, base, base_type]],
                                          payload_type], payload_kind], read_type]:
            old_form = (
                not any(SCOPED_ENUM_PAYLOAD[move][0] == variant for move in move_kinds)
                and variant != '"Err"' and local is None and isinstance(payload_type, list)
                and len(payload_type) == 3 and payload_type[:2] == ["Typ", "MutRef"]
            )
            allowed_type = old_form or any(
                local == expected and SCOPED_ENUM_PAYLOAD[move] == (variant, payload_type)
                for move, expected in scoped_moves
            )
            return (
                allowed_type and base == scrutinee and base_type == scrutinee_type
                and guard_kind == payload_kind == INFERRED_SPEC_READ
                and resolved_type == read_type == payload_type == expected_payload
                and field_op == ["FieldOpr", ":datatype", datatype, ":variant", variant, ":field", '"0"',
                                 ":get_variant", "false", ":check", ["VariantCheck", "None"]]
            )
        case _:
            return False


def is_has_resolved(assumption, scoped_moves=()):
    """Whether an `AssertAssume` form is Verus's own assumption that a moved value is resolved."""
    if len(assumption) != 8 or field(assumption, ":msg") != "None":
        return False
    expr = field(assumption, ":expr")
    if is_resolved_enum_temporary(expr, scoped_moves):
        return True
    match expr:
        case ["@@", _, [">", "UnaryOpr", ["UnaryOpr", "HasResolved", resolved_type],
                         ["@@", _, [">", "ReadPlace", ["@@", _, ["Place", *place], place_type], read_kind], read_type]],
              ["Typ", "Bool"]]:
            # The inference pass synthesizes a spec read with VIR's unset read ID.
            return bool(place) and place_type == read_type == resolved_type and read_kind == INFERRED_SPEC_READ
        case _:
            return False


def frame_local_identity(node):
    match node:
        case ["VarIdent", str(name), ["VarIdentDisambiguate", kind, str(number)]] if (
            kind in ("RustcId", "ResInfTemp") and re.fullmatch(r"0|[1-9][0-9]{0,19}", number)
        ):
            return name, kind, number
        case _:
            return None


def frame_local_bindings(function):
    """Assign stable local numbers from function parameters and pattern bindings."""
    bindings = {}
    for node in walk(function):
        if not isinstance(node, list) or not node or node[0] not in ("Param", "PatternBinding"):
            continue
        identity = frame_local_identity(field(node, ":name"))
        if identity is not None and identity not in bindings:
            bindings[identity] = str(len(bindings))
    return bindings


def frame_resolution_shape(node, bindings):
    if not isinstance(node, list):
        return node
    if node and node[0] == "@@":
        return ["@@", "_", *(frame_resolution_shape(child, bindings) for child in node[2:])]
    identity = frame_local_identity(node)
    if identity is not None:
        name, kind, _ = identity
        return ["VarIdent", name, ["VarIdentDisambiguate", kind, bindings[identity]]]
    return [frame_resolution_shape(child, bindings) for child in node]


def frame_resolution_fingerprint(assumption, bindings):
    if len(assumption) != 8 or field(assumption, ":msg") != "None":
        return None
    expr = field(assumption, ":expr")
    if not isinstance(expr, list) or len(expr) != 4 or expr[0] != "@@":
        return None
    logic = expr[2]
    if not isinstance(logic, list) or logic[:3] != [">", "Logical", ["LogicalOp", "Implies"]]:
        return None
    nodes = [node for node in walk(expr) if isinstance(node, list)]
    reads = [node for node in nodes if node[:2] == [">", "ReadPlace"]]
    if not reads or any(node[-1] != INFERRED_SPEC_READ for node in reads):
        return None
    if not any(node[:2] == ["UnaryOpr", "HasResolved"] for node in nodes):
        return None
    identities = {identity for node in nodes if (identity := frame_local_identity(node)) is not None}
    if not identities or not identities.issubset(bindings):
        return None
    return sha256(repr(frame_resolution_shape(assumption, bindings)).encode()).hexdigest()


def uses_in_body(function, views):
    """The trust-adding uses inside one function's specification and body: pattern -> count."""
    found = {}
    module = field(function, ":owning_module")
    path = fun_path(field(function, ":name"))
    scoped_moves = ()
    expected_frame_moves = Counter()
    frame_moves = Counter()
    if isinstance(module, str) and path is not None:
        owner = module_name(module)
        if module_name(path).startswith(owner + "::"):
            expected_frame_moves = Counter(CORE_ENUM_RESOLUTIONS.get(module_name(path), ()))
            scoped_moves = SCOPED_ENUM_MOVES.get(owner, {}).get(within(path, module), ())

    bindings = frame_local_bindings(function) if expected_frame_moves else {}

    def add(pattern):
        found[pattern] = found.get(pattern, 0) + 1

    for node in walk([field(function, key) for key in (":require", ":ensure", ":body", ":decrease")]):
        if not isinstance(node, list) or len(node) < 2:
            continue
        if node[0] == ">" and node[1] == "AssertAssume" and field(node, ":is_assume") == "true":
            if not is_has_resolved(node, scoped_moves):
                fingerprint = frame_resolution_fingerprint(node, bindings) if expected_frame_moves else None
                if fingerprint in expected_frame_moves:
                    frame_moves[fingerprint] += 1
                else:
                    add("assume")
        if node[0] == ">" and node[1] == "Call":
            target = field(node, ":target")
            if isinstance(target, list):
                for part in target:
                    path = fun_path(part)
                    if path is None:
                        continue
                    if path.endswith("::assume_new"):
                        add("assume_new")
                    if path in views:
                        add("view_new")
        if node[0] == ">" and node[1] == "Ctor" and len(node) >= 4:
            if node[2] == ["Dt", "Path", ORDERING] and node[3] == '"Relaxed"':
                add("relaxed")
        if node[0] == "Pattern" and len(node) >= 4 and node[1] == "Constructor":
            if node[2] == ["Dt", "Path", ORDERING] and node[3] == '"Relaxed"':
                add("relaxed")
    if frame_moves != expected_frame_moves:
        add("assume")
    return found


def last(path):
    """The last segment of a VIR path: the name of the item it holds."""
    return module_name(path).rsplit("::", 1)[-1]


def within(path, module):
    """A function's path below its module (`impl&%2::enter`): methods of the same name in two impls stay apart. The
    impl number is the impl's place in the module, so a new impl before it renumbers the rows: that fails closed."""
    path, module = module_name(path), module_name(module)
    return path[len(module) + 2 :] if path.startswith(module + "::") else last(path)


def crate_uses(items, crate, by_item=None, audited_modules=()):
    """(module, pattern) -> count for the crate's own items, and how many of its functions the log holds. `by_item`, a
    dict, gets (module, pattern) -> {item name: count} for every pattern but `objective_impl` (the VIR names an
    `Objective` impl only by its number in the module). Explicitly audited modules count external functions even
    without any verified function in or above them."""
    views = view_constructors(items)
    counts = {}
    functions = 0

    def add(module, pattern, count=1, item=None):
        key = (module_name(module), pattern)
        counts[key] = counts.get(key, 0) + count
        if by_item is not None and item is not None:
            names = by_item.setdefault(key, {})
            names[item] = names.get(item, 0) + count

    own = crate + "::"
    scoped = set(audited_modules)
    external = []
    for item in items:
        if isinstance(item, list) and len(item) >= 2 and item[0] == "external_fn":
            path = fun_path(item[1])
            if path is not None and path.startswith(own):
                external.append(path)
            continue
        function = spanned(item, "Function")
        if function is not None:
            path = fun_path(field(function, ":name"))
            if path is not None and not path.startswith(own):
                # A specification of another crate's function (`assume_specification[ i64::swap_bytes ]`) keeps the
                # foreign name; the crate that wrote it is the one its `:proxy` names.
                proxy = field(function, ":proxy")
                if isinstance(proxy, list) and len(proxy) == 3 and proxy[0] == "@" and isinstance(proxy[2], str):
                    if proxy[2].startswith(own):
                        add(proxy[2].rsplit("::", 1)[0], "fn_specification", item=module_name(path))
                continue
            if path is None:
                continue
            functions += 1
            module = field(function, ":owning_module")
            if not isinstance(module, str):
                continue  # The record check rejects a missing owner for proven functions.
            scoped.add(module_name(module))
            if field(field(function, ":attrs") or [], ":is_external_body") == "true":
                add(module, "external_body", item=within(path, module))
            if field(function, ":proxy") not in (None, "None"):
                add(module, "fn_specification", item=within(path, module))
            for pattern, count in uses_in_body(function, views).items():
                add(module, pattern, count, item=within(path, module))
            continue
        datatype = spanned(item, "Datatype")
        if datatype is not None:
            module = field(datatype, ":owning_module")
            if isinstance(module, str) and module.startswith(own) and field(datatype, ":proxy") not in (None, "None"):
                add(module, "type_specification", item=last(field(datatype, ":name")[2]))
            continue
        if isinstance(item, list) and len(item) == 3 and item[0] == "trait_impl" and item[2] == OBJECTIVE:
            if item[1].startswith(own):
                add(item[1].rsplit("::", 1)[0], "objective_impl")
    for path in external:
        module = re.sub(r"::impl&%\d+$", "", module_name(path).rsplit("::", 1)[0])
        parts = module.split("::")
        if any("::".join(parts[:end]) in scoped for end in range(1, len(parts) + 1)):
            add(module, "external_fn", item=within(path, module))
    return counts, functions


def verified_members(root):
    """The crate names of the workspace members whose manifest asks Verus to verify them."""
    workspace = tomllib.loads((root / "Cargo.toml").read_text())["workspace"]
    found = set()
    for member in workspace.get("members", []):
        manifest = tomllib.loads((root / member / "Cargo.toml").read_text())
        package = manifest.get("package", {})
        if package.get("metadata", {}).get("verus", {}).get("verify") is True:
            found.add(package["name"].replace("-", "_"))
    return found


class ProvenFile:
    """A proven file: its path, its module (`crate::a::b`), the state machines it declares, whether it calls
    `objective_tokens!` and whether it defines a function."""

    def __init__(self, path, module, text, outer_rules=(), externs=(), *, requires_body=False):
        self.path = path
        self.module = module
        self.requires_body = requires_body
        self.machines, self.objective_modules = {}, set()
        self.plain_machines = set()
        for owner, macro, prefix, span in source_macro_calls(text, module, outer_rules, externs):
            if macro == "tokenized_state_machine":
                if len(prefix) == 2 and IDENTIFIER.fullmatch(prefix[0]):
                    name = f"{owner}::{prefix[0].removeprefix('r#')}"
                    if span is not None:
                        self.machines[name] = f"{path}:{span}"
                        if prefix[1] == "{":
                            self.plain_machines.add(name)
            elif macro == "objective_tokens":
                self.objective_modules.add(owner)
        try:
            self.functions = Counter(source_functions(text, module, self.machines))
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error

    def machine_span(self, module, pattern):
        """Only the machine itself emits checks. Two direct children also emit external token methods."""
        if pattern not in ("external_body", "assume"):
            return None
        if module in self.machines:
            return self.machines[module]
        parent, _, child = module.rpartition("::")
        if pattern == "external_body" and child in ("show", "take_step"):
            return self.machines.get(parent)
        return None


def proof_lists(root):
    workspace = tomllib.loads((root / "Cargo.toml").read_text())["workspace"]
    for member in workspace.get("members", []):
        listed = root / member / FILE_LIST
        if not listed.is_file():
            if member == CORE:
                raise ValueError(f"{CORE}: missing production proof file list")
            continue
        crate = tomllib.loads((root / member / "Cargo.toml").read_text())["package"]["name"].replace("-", "_")
        yield member, crate, tomllib.loads(listed.read_text()).get("proven", [])


def check_inventory(root):
    required = set(ROOTS.values())
    verified = verified_members(root)
    listed = {crate for _, crate, proven in proof_lists(root) if proven}
    if verified != required or listed != required:
        raise ValueError(f"expected {sorted(required)}, verified {sorted(verified)}, proven {sorted(listed)}")


def read_proven(root, *, only=None):
    """Read the proven files and declaration modules for the requested crates."""
    found, sourced = {}, {}
    for member, crate, proven in proof_lists(root):
        if only is not None and crate not in only:
            continue
        texts = {
            path.relative_to(root / member).as_posix(): path.read_text() for path in (root / member / "src").rglob("*.rs")
        }
        member_dir = (root / member).resolve()
        production = {}
        if member == CORE:
            missing = CORE_MODULES.keys() - set(proven)
            if missing:
                raise ValueError(f"{CORE}: missing core proof sources: {sorted(missing)}")
        for relative in proven:
            if member == CORE:
                if relative in CORE_MODULES:
                    production[relative] = CORE_MODULES[relative]
                elif not relative.startswith(("src/ingest/", INGEST_CLIENTS)):
                    raise ValueError(f"{member}/{relative}: expected an explicitly inventoried core proof input")
                elif relative.startswith("src/ingest/") and "/verus/" not in relative:
                    production[relative] = pathlib.PurePosixPath(relative).stem
            elif not relative.startswith(PROOF_CLIENTS):
                continue
            path = pathlib.PurePosixPath(relative)
            source = member_dir / path
            if (path.as_posix() != relative or ".." in path.parts or path.suffix != ".rs"
                    or source.resolve() != source or not source.is_file()):
                kind = "core proof input" if member == CORE else f"proof client beneath {PROOF_CLIENTS}"
                raise ValueError(f"{member}/{relative}: expected a regular {kind}")
            texts[relative] = source.read_text()
        if member == CORE and not any(path.startswith("src/ingest/") and "/verus/" not in path for path in production):
            raise ValueError(f"{CORE}: no proven production ingest sources")
        rules = {}
        modules = modules_of(crate, texts, inherited_rules=rules)
        sourced[crate] = set(modules.values())
        if member == CORE:
            pins = tomllib.loads((member_dir / FILE_LIST).read_text()).get("trusted", {})
            for expected_module, relative in TRUSTED_FLOW_MODULES.items():
                if relative not in modules:
                    continue
                source = member_dir / relative
                if (modules[relative] != expected_module
                        or not texts[relative].startswith("// verus: trusted\n")
                        or sha256(source.read_bytes()).hexdigest() != pins.get(relative)):
                    raise ValueError(f"{CORE}/{relative}: trusted flow-control pin or module differs")
        externs = crate_externs(texts.get("src/lib.rs", texts.get("src/main.rs", "")))
        for relative in proven:
            if relative not in modules:
                raise ValueError(f"{member}/{relative}: proven, but no module in the proof build declares this file")
            if relative in production:
                prefix = crate if relative in FLOW_MODULES else f"{crate}::verus"
                expected = f"{prefix}::{production[relative]}"
                if modules[relative] != expected:
                    raise ValueError(f"{member}/{relative}: expected production module {expected}")
            found.setdefault(crate, []).append(ProvenFile(
                posixpath.normpath(f"{member}/{relative}"), modules[relative], texts[relative], rules[relative], externs,
                requires_body=relative.startswith(PROOF_CLIENTS) or relative in production,
            ))
    return found, sourced


EXPANSION = re.compile(r'"([^"]+:\d+:\d+: \d+:\d+) \(#([1-9][0-9]*)\)"')


@dataclass(frozen=True)
class Span:
    source: str
    bounds: tuple
    context: int


def parse_span(text):
    match = re.fullmatch(r'"([^"]+):([1-9]\d*):([1-9]\d*): ([1-9]\d*):([1-9]\d*) \(#(0|[1-9]\d*)\)"', text)
    if not match:
        return None
    row, col, last_row, last_col, context = map(int, match.groups()[1:])
    # Mounted files retain the relative #[path] spelling.
    return Span(posixpath.normpath(match[1]), ((row, col), (last_row, last_col)), context)


@dataclass(frozen=True)
class Record:
    source: str
    path: str
    owner: str | None
    mode: str
    body: Span | None
    external: bool
    signature: Span | None
    inherited: str | None

    @property
    def has_body(self):
        return self.body is not None

    def matches(self, definition):
        if not self.signature or self.owner != definition.module or self.mode != definition.mode:
            return False
        start, end = self.signature.bounds
        return start <= definition.position < end and bool(self.signature.context) == (
            definition.templated or definition.derived
        )

    def matches_twin(self, stub, definition):
        if not self.signature or self.owner != stub.owner or self.mode != stub.mode:
            return False
        # With a split signature Verus spans the attribute, but the block keeps the stub's context.
        if not definition.templated and self.signature.bounds == definition.attribute:
            return self.signature.context != 0
        return self.signature == stub.signature


def executable_body(body):
    """The pinned printer emits a typed block, sometimes coerced from the never type."""
    match body:
        case ["@@", str(span), [">", "NeverToAny", ["@@", inner, *rest]], ["Typ", "Decorate", *_]] if span == inner:
            body = ["@@", inner, *rest]
    match body:
        case ["@@", str(span), [">", "Block", list(), _], ["Typ", str(), *_]]:
            return parse_span(span)
    return None


def inherited_method(function, path, module):
    """An inherited method has a synthetic name and refers to its trait's exact method."""
    kind = field(function, ":kind")
    if not isinstance(kind, list) or kind[:2] != ["FunctionKind", "TraitMethodImpl"]:
        return None
    method = fun_path(field(kind, ":inherit_body_from"))
    if not method or method != fun_path(field(kind, ":method")):
        return None
    trait, _, name = method.rpartition("::")
    implementation = field(kind, ":impl_path")
    if (not isinstance(implementation, str) or not re.fullmatch(r"impl&%[0-9]+", last(implementation))
            or trait != field(kind, ":trait_path") or implementation != f"{module}::{last(implementation)}"
            or path != f"{module}::default%{last(implementation)}%%%{name}"):
        return None
    return module_name(method)


def function_paths(items, crate):
    """Return crate paths, files, body records and the unique compiler expansions of generated functions."""
    paths, files = set(), set()
    records = []
    expansions, contexts = {}, {}
    for item in items:
        function = spanned(item, "Function")
        if function is None:
            continue
        path = fun_path(field(function, ":name"))
        if path is not None and path.startswith(crate + "::"):
            name = module_name(path)
            file = item[1].strip('"').split(":", 1)[0]
            source = posixpath.normpath(file)
            files.add(source)
            mode = field(function, ":mode")
            body = field(function, ":body")
            external = field(field(function, ":attrs") or [], ":is_external_body") == "true"
            block = executable_body(body) if mode in ("Exec", "Proof") and not external else None
            owning_module = field(function, ":owning_module")
            owner_name = module_name(owning_module) if isinstance(owning_module, str) else None
            inherited = inherited_method(function, path, owning_module)
            records.append(Record(source, name, owner_name, mode, block, external, parse_span(item[1]), inherited))
            # Only a unique function from a single compiler expansion can belong to a machine.
            # Source-written proofs inside the invocation have their own spans.
            if name in paths:
                expansions.pop(name, None)
            elif match := EXPANSION.fullmatch(item[1]):
                span, context = match.groups()
                if contexts.setdefault(span, context) != context:
                    contexts[span] = None
                expansions[name] = (owner_name, span)
            paths.add(name)
    generated = {name: origin for name, origin in expansions.items() if contexts[origin[1]] is not None}
    return paths, files, records, generated


def nearest_module(module, modules):
    """Find the innermost listed module containing this path."""
    while module not in modules and "::" in module:
        module = module.rpartition("::")[0]
    return module


def recorder_adapter(record):
    return (RECORDER_ADAPTERS.get(record.owner) == record.source
            and record.path.rpartition("::")[0] == record.owner)


def derived_equality_spec(record):
    if record.mode != "Spec" or record.external or not comparison_standard_source(record):
        return False
    owner, _, name = record.path.rpartition("::")
    if owner != record.owner:
        return False
    if owner == "euhedral_core::flow_control::vertex_operations":
        return name == "default%extension_impl%impl&%1%%%obeys_eq_spec"
    return owner == "euhedral_core::verus::average_flow" and re.fullmatch(
        r"default%extension_impl%impl&%[0-9]+%%%obeys_eq_spec", name
    ) is not None


def comparison_standard_source(record):
    # Direct Verus uses a crate-relative span. Cargo uses a registry or versioned vendor directory.
    source = pathlib.PurePosixPath(record.source)
    return (record.source == "std_specs/cmp.rs" or source.match(f"registry/src/*/{VSTD_CMP}")
            or source.match(f"vendor/{VSTD_CMP}"))


def routing_comparison_default(record):
    if record.owner != ROUTING_POLICY_MODULE or record.external or not comparison_standard_source(record):
        return False
    owner, _, name = record.path.rpartition("::")
    if owner != record.owner:
        return False
    if record.mode == "Spec":
        return record.inherited is None and re.fullmatch(
            r"default%extension_impl%impl&%[0-9]+%%%obeys_(?:eq|partial_cmp|cmp)_spec", name
        ) is not None
    # The pinned compiler also emits the exact inherited Ord and PartialOrd declarations.
    inherited = record.inherited
    if record.mode != "Exec" or record.has_body or inherited not in {
        "core::cmp::Ord::max", "core::cmp::Ord::min",
        "core::cmp::PartialOrd::lt", "core::cmp::PartialOrd::le",
        "core::cmp::PartialOrd::gt", "core::cmp::PartialOrd::ge",
    }:
        return False
    method = re.escape(inherited.rpartition("::")[2])
    return re.fullmatch(rf"default%impl&%[0-9]+%%%{method}", name) is not None


def service_hook_declaration(file, record, local_name):
    if (file.path != f"{CORE}/src/flow_control/upstream_handoff.rs"
            or record.external or record.has_body
            or local_name not in {
                "ServiceHooks::complete", "ServiceHooks::acquire",
                "ServiceHooks::release", "ServiceHooks::observe", "ServiceHooks::discharged",
                "ServiceHooks::completed_observation", "ServiceHooks::acquisition_observation",
            }):
        return False
    spec_declarations = {
        "ServiceHooks::discharged", "ServiceHooks::completed_observation", "ServiceHooks::acquisition_observation",
    }
    expected_mode = "Spec" if local_name in spec_declarations else "Exec"
    return record.mode == expected_mode and any(
        definition.declaration
        and local_name == f"{definition.parent}::{definition.name}"
        and record.matches(definition)
        for definition in file.functions
    )


def check_clients(files, records, sourced=()):
    """Require mounted clients to supply a body and keep all records inside their exact module."""
    clients = {file.module: file for file in files if file.requires_body}
    if not clients:
        return []
    sources = {file.path: file for file in clients.values()}
    problems = []
    mounted = set()
    with_bodies = set()
    for record in records:
        if recorder_adapter(record) or derived_equality_spec(record):
            continue
        source, path, owner_name = record.source, record.path, record.owner
        trusted = TRUSTED_FLOW_MODULES.get(owner_name)
        if trusted and owner_name in sourced and path.startswith(owner_name + "::"):
            local_name = within(path, owner_name)
            if (source == f"{CORE}/{trusted}" and re.fullmatch(r"(?:impl&%[0-9]+::)?[^:]+", local_name)
                    or routing_comparison_default(record)):
                continue  # Only direct or impl members of inventory-pinned trusted child modules.
        module, _, _ = path.rpartition("::")
        # An unknown descendant must still answer to its nearest mounted client.
        file = sources.get(source) or clients.get(nearest_module(module, clients))
        if file is None and owner_name:
            file = clients.get(nearest_module(owner_name, clients))
        if file is None:
            continue
        owner = file.module
        if file.path == f"{CORE}/{FRAME_BATCH}" and owner_name == file.module + "::cursor":
            owner = owner_name
        local_name = within(path, owner) if path.startswith(owner + "::") else ""
        if (
            source != file.path
            or owner_name != owner
            or (not re.fullmatch(r"(?:impl&%[0-9]+::)?[^:]+", local_name)
                and not service_hook_declaration(file, record, local_name))
        ):
            problems.append(
                f"{file.path}: VIR function `{path}` has source `{source}` and owner {owner_name!r}, "
                f"expected a function in `{file.module}` from this file"
            )
            continue
        if path in mounted:
            problems.append(f"{file.path}: VIR function `{path}` appears more than once")
            continue
        mounted.add(path)
        if record.has_body:
            with_bodies.add(file.module)
    for file in clients.values():
        if file.path in UTILITY_SPECS and all(f.mode == "Spec" for f in file.functions):
            continue
        if file.module not in with_bodies:
            problems.append(f"{file.path}: no Exec or Proof function body in its module `{file.module}`")
    return problems


def check_definitions(file, records):
    """Pair source definitions to their own VIR records, including each expansion of a method template."""
    by_name = defaultdict(list)
    by_path = {}
    problems = []
    for record in records:
        if record.path in by_path:
            problems.append(f"{file.path}: VIR function `{record.path}` appears more than once")
        by_path[record.path] = record
        parent, _, name = record.path.rpartition("::")
        if re.search(r"::impl&%[0-9]+$", parent):
            parent = parent.rpartition("::")[0] + "::impl"
        by_name[parent, name].append(record)

    covered = set()
    defaults = set()
    impl_contexts = {}
    for definition, count in file.functions.items():
        if definition.mode == "Spec":
            continue
        parent = definition.container
        matches = [
            r for r in by_name[parent, definition.name]
            if r.matches(definition) and r.path not in covered
        ]
        if (definition.declaration or definition.derived) and not matches:
            # Native trait declarations and compiler derives need not emit a function.
            continue
        if len(matches) != count:
            problems.append(
                f"{file.path}:{definition.position[0]}: expected {count} {definition.mode} "
                f"record(s) for `{parent}::{definition.name}`, found {len(matches)}"
            )
            continue
        if len({record.signature.context for record in matches}) != count:
            problems.append(f"{file.path}: repeated expansion for `{parent}::{definition.name}`")
        for record in matches:
            context = record.signature.context
            if definition.templated and definition.parent == "impl":
                implementation = record.path.rpartition("::")[0]
                if impl_contexts.setdefault(implementation, context) != context:
                    problems.append(f"{file.path}: inconsistent expansion for `{implementation}`")
            covered.add(record.path)
            if definition.declaration:
                if record.external or record.has_body:
                    problems.append(f"{file.path}: expected a trait declaration for `{record.path}`")
                continue
            checked = record
            if record.external:
                twin = record.path.rpartition("::")[0] + "::" + STUB + definition.name
                checked = by_path.get(twin)
                if not checked or not checked.matches_twin(record, definition):
                    problems.append(f"{file.path}: no matching verified twin for `{record.path}`")
                    continue
                covered.add(twin)
            if not checked.has_body:
                problems.append(f"{file.path}: no {record.mode} body for `{record.path}`")
            elif checked.body != Span(file.path, definition.body, context):
                problems.append(f"{file.path}: wrong {record.mode} body origin for `{record.path}`")
            elif definition.parent not in ("", "impl"):
                # A generated default points to the trait method's own signature or attribute.
                for method in (record, checked):
                    defaults.add((method.path, method.mode, method.signature))

    for record in records:
        if record.path in covered:
            continue
        if not record.external and (record.inherited, record.mode, record.signature) in defaults:
            continue
        if record.external or STUB in record.path or record.mode != "Spec":
            problems.append(f"{file.path}: unresolved VIR function `{record.path}`")
    return problems


def check_proven(crate_files, sourced, items, crate, functions, files, records, generated):
    """Check source ownership before applying any exemptions for generated code."""
    problems = []
    by_item = {}
    modules = {file.module: file for file in crate_files}
    sources = {file.path: file for file in crate_files}
    boundaries = set(modules) | set(sourced)
    crate_uses(items, crate, by_item, audited_modules=modules)
    grouped = defaultdict(list)
    invalid = set()
    projections = Counter()
    flow_projection_records = defaultdict(Counter)
    flow_projection_names = {
        ("euhedral_core::flow_control::hot_receiver", "impl&%0::arrow_0"): (
            "impl&%0::arrow_Retry_0", "impl&%0::arrow_Cancel_0", "impl&%0::arrow_Terminate_0",
        ),
        ("euhedral_core::flow_control::vertex_operations", "impl&%5::arrow_1"): (
            "impl&%5::arrow_Socket_1", "impl&%5::arrow_Core_1",
        ),
    }
    for record in records:
        module = record.owner
        parent = record.path.rpartition("::")[0]
        file = sources.get(record.source) or modules.get(nearest_module(parent, boundaries))
        if not file and module:
            file = modules.get(nearest_module(module, boundaries))
        if not file:
            continue
        # A default is spanned at the trait definition, which can be outside this module.
        if not record.external:
            if (record.mode == "Spec" and STUB not in record.path
                    and (record.inherited or last(record.path).startswith("default%extension_impl%"))):
                continue
            if (record.inherited == "core::iter::traits::iterator::Iterator::size_hint"
                    and record.source.endswith("/std_specs/iter.rs") and record.mode == "Exec"):
                continue
        if (not module or not record.path.startswith(module + "::") or file.path != record.source
                or nearest_module(module, boundaries) != file.module):
            problems.append(f"{file.path}: inconsistent source or owner for VIR function `{record.path}`")
            invalid.add(file)
            continue
        span = file.machine_span(module, "external_body")
        if (span and generated.get(record.path) == (module, span)
                and re.fullmatch(r"(?:impl&%[0-9]+::)?[^:]+", within(record.path, module))):
            if record.mode == "Spec" and not record.external and module in file.plain_machines:
                projection = re.fullmatch(r"impl&%0::arrow_\w+_([0-9]+)", within(record.path, module))
                if projection:
                    projections[module, f"impl&%0::arrow_{projection[1]}"] += 1
            continue
        if record.mode == "Spec" and not record.external:
            local = within(record.path, module)
            for key, variants in flow_projection_names.items():
                if module == key[0] and local in variants:
                    flow_projection_records[key][local] += 1
        grouped[file].append(record)
    for (module, pattern), names in sorted(by_item.items()):
        file = modules.get(nearest_module(module, boundaries))
        if pattern not in UNCHECKED or file is None:
            continue
        span = file.machine_span(module, pattern)
        for item in sorted(names):
            origin = generated.get(f"{module}::{item}")
            if span and origin == (module, span) and re.fullmatch(r"(?:impl&%[0-9]+::)?[^:]+", item):
                continue
            if pattern == "external_fn":
                if item == "_" and module in file.objective_modules:
                    continue
                key = (module, item)
                if (key in flow_projection_names and names[item] == 1
                        and flow_projection_records[key] == Counter(flow_projection_names[key])
                        and f"{module}::{item}" not in functions):
                    continue
                # Unspanned positional projections share a field index across generated variants.
                if (projections[module, item] >= 2 and names[item] == 1
                        and f"{module}::{item}" not in functions):
                    continue
            if pattern == "external_body" and STUB not in item:
                prefix, _, name = f"{module}::{item}".rpartition("::")
                if f"{prefix}::{STUB}{name}" in functions:
                    continue  # The source match below requires a unique verified twin.
            invalid.add(file)
            problems.append(f"{file.path}: `{item}` is `{pattern}`, which a proven file may not hold")
    for file in crate_files:
        if file in invalid:
            continue
        if file.path not in files and any(not f.declaration and not f.derived for f in file.functions):
            problems.append(f"{file.path}: proven, but Verus checked none of its functions")
        else:
            problems.extend(check_definitions(file, grouped[file]))
    return problems


def check(logs, proven, crates=(), sourced=None):
    """The problems found in each crate's log (logs: crate -> log text or None) for the proven files (crate ->
    [ProvenFile]); `crates`, roots that must supply a proven body; `sourced`, crate -> the modules with a file of their
    own."""
    problems = []
    seen = {}
    for crate in sorted(set(proven) | set(logs) | set(crates)):
        text = logs.get(crate)
        if not text:
            problems.append(f"{crate}: no VIR log, or an empty one: the check cannot see what Verus checked")
            continue
        previous = seen.setdefault(text, crate)
        if previous != crate:
            problems.append(f"{crate}: VIR log has the same contents as {previous}")
        try:
            items = parse(text)
        except ValueError as error:
            problems.append(f"{crate}: {error}")
            continue
        # Independent jobs cannot compare their logs. A combined log must not serve two roots.
        if crate in ROOTS.values():
            foreign = set(ROOTS.values()) - {crate}
            for item in items:
                function = spanned(item, "Function")
                if function is None or field(function, ":mode") not in ("Exec", "Proof"):
                    continue
                path = fun_path(field(function, ":name"))
                if path and path.partition("::")[0] in foreign and executable_body(field(function, ":body")):
                    problems.append(f"{crate}: foreign verified body in VIR: {path}")
                    break
        crate_files = proven.get(crate, [])
        functions, files, records, generated = function_paths(items, crate)
        proven_paths = {file.path for file in crate_files}
        if crate in crates and not any(r.has_body and r.source in proven_paths for r in records):
            problems.append(f"{crate}: no Exec or Proof function body from a proven file in its VIR log")
        if not functions:
            problems.append(f"{crate}: the VIR log holds none of the crate's functions")
        crate_sources = (sourced or {}).get(crate, ())
        client_problems = check_clients(crate_files, records, crate_sources)
        if not functions or client_problems:
            problems.extend(client_problems)
            continue
        problems.extend(check_proven(crate_files, crate_sources, items, crate,
                                     functions, files, records, generated))
    return problems


def main(argv):
    try:
        if argv == ["--check-inventory"]:
            check_inventory(ROOT)
            return 0
        if len(argv) not in (1, 2):
            raise SystemExit(__doc__)
        directory = pathlib.Path(argv[0])
        layer = argv[1] if len(argv) == 2 else None
        if layer is not None and layer not in ROOTS:
            raise ValueError(f"unknown proof layer: {layer}")
        if layer is not None:
            check_inventory(ROOT)
        crate = ROOTS.get(layer)
        proven, sourced = read_proven(ROOT, only={crate} if crate else None)
    except ValueError as error:
        print(f"FAIL {error}")
        return 1
    crates = {crate} if crate else verified_members(ROOT)
    logged = {path.name for path in directory.iterdir() if path.is_dir()} if directory.is_dir() else set()
    if layer is not None:
        if set(proven) != {crate}:
            print(f"FAIL {layer}: no proven files for {crate}")
            return 1
        if logged != {crate}:
            print(f"FAIL {layer}: expected only {crate} VIR, got {sorted(logged)}")
            return 1
        counts = (["vstd"] if layer == "weak" else []) + [crate.replace("_", "-")]
        if check_verified.main(["check_verified", directory / "verify.log", *counts]):
            return 1
    logs = {}
    paths = {}
    for crate in sorted(set(proven) | logged | crates):
        log = directory / crate / "crate.vir"
        if not log.is_file():
            logs[crate] = None
            continue
        stat = log.stat()
        previous = paths.setdefault((stat.st_dev, stat.st_ino), crate)
        if previous != crate:
            print(f"FAIL {crate}: VIR path points to the same file as {previous}")
            return 1
        logs[crate] = log.read_text()
    problems = check(logs, proven, crates | set(proven), sourced)
    for problem in problems:
        print(f"FAIL {problem}")
    if not problems:
        files = sum(len(files) for files in proven.values())
        print(f"ok: source and VIR checks passed for {files} proven files in {', '.join(sorted(logs))}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
