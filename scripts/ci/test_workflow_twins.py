#!/usr/bin/env python3
"""Pins .gitea/workflows/ci.yml and .github/workflows/ci.yml to each other, and the Gitea one to what its jobs promise.
Run: python3 scripts/ci/test_workflow_twins.py (needs PyYAML).

The two files are twins: for the jobs both have, the steps that are not forge-only are the same, key for key and in
order. A forge-only step has a name that ends in `(gitea)` or `(github)`; a step that `uses` an action may differ, since
the actions differ (checkout, caches, artifacts). The `ci-ok` needs list may differ. Everything else a job promises
(which jobs a change runs, the leases, the device job, the one place a secret is read) is pinned for the Gitea file below.
The Bazel jobs are pinned in `Bazel`: `bazel test //... --config=ci`, Bazel Clippy, and forge's C7 in `bazel`,
release stress and replay tests in the parallel `bazel-release` job (both files, on `arbiter-docker-bazel` with no
token on Gitea), forge's repo check fetched from forge's main, the GPU device job on `arbiter-gpu-bazel`, all of it in
`ci-ok`, and every Bazel input running them. On both forges Windows runs Bazel-only (`windows-bazel` on Gitea,
`bazel-windows` on GitHub), Linux Cargo runs only checks Bazel does not cover (`cargo-checks`, `miri-build`, `miri`),
and no job calls a workflow or reads a secret.
"""

import ast
import copy
import glob
import json
import os
import pathlib
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..")
sys.path.insert(0, HERE)
import affected  # noqa: E402


def load(path):
    with open(os.path.join(ROOT, path)) as f:
        doc = yaml.safe_load(f)
    doc["on"] = doc.pop(True, doc.get("on"))  # YAML reads a bare `on` as the boolean
    return doc


GITEA = load(".gitea/workflows/ci.yml")
GITHUB = load(".github/workflows/ci.yml")
CACHE_WARM = load(".github/workflows/cache-warm.yml")
TWIN_JOBS = ["changes", "cargo-checks", "bazel", "bazel-release", "miri-build", "miri", "verus", "ci-ok"]
DOCKER_LABELS = {"arbiter-docker", "arbiter-docker-unconfined", "arbiter-docker-bazel", "arbiter-gpu-bazel"}
WINDOWS_LABEL = "arbiter-windows"
ABSOLUTE_SHELL = "/usr/bin/bash --noprofile --norc -eo pipefail {0}"
SECRETS = re.compile(r"\bsecrets\b")  # `secrets.X`, `toJSON(secrets)` and `secrets[...]` alike
CHANGES_OUTPUT = re.compile(r"needs\.changes\.outputs\.(\w+)")
ANY_OR_LINT = "needs.changes.outputs.any == 'true' || needs.changes.outputs.lint_any == 'true'"
BAZEL_RELEASE_IF = (
    "needs.changes.outputs.any == 'true' && ("
    "needs.changes.outputs.euhedral_core == 'true' || "
    "needs.changes.outputs.euhedral_graph == 'true' || "
    "needs.changes.outputs.euhedral_gpu == 'true')"
)
BAZEL_WINDOWS = "bazel test //... --config=ci --platforms=@euhedral_build//platforms:windows_x86_64"
BAZEL_WINDOWS_RING = (
    "bazel test //euhedral-io:unit_test --config=ci --platforms=@euhedral_build//platforms:windows_x86_64 "
    "--test_output=all --test_arg=win::live::the_machines_ring_is_reported --test_arg=--exact --test_arg=--nocapture"
)
BAZEL_WINDOWS_MEMORY_CUDA_UNIT = (
    "bazel test //euhedral-memory:unit_cuda_test --config=ci --platforms=@euhedral_build//platforms:windows_x86_64 "
    "--test_tag_filters=gpu --test_arg=loader::tests"
)
BAZEL_WINDOWS_GPU_CUDA_UNIT = (
    "bazel test //euhedral-gpu:unit_cuda_test --config=ci --platforms=@euhedral_build//platforms:windows_x86_64 "
    "--test_tag_filters=gpu --test_arg=cuda::"
)
BAZEL_WINDOWS_MEDIA_CUDA_UNIT = (
    "bazel test //euhedral-media:unit_cuda_test --config=ci --platforms=@euhedral_build//platforms:windows_x86_64 "
    "--test_tag_filters=gpu"
)
SHORT_OUTPUT_BASE = 'echo "startup --output_base=C:/b" > user.bazelrc'
BAZEL_CLIPPY_RUN = (
    'seen=" "\n'
    "root_targets=()\n"
    "for crate in $CRATES $LINT_CRATES; do\n"
    '  case "$seen" in\n'
    '    *" $crate "*) continue ;;\n'
    "  esac\n"
    '  seen="$seen$crate "\n'
    '  if [ -f "$crate/clippy.toml" ]; then\n'
    '    bazel build "//$crate:all" --config=ci --config=clippy '
    '"--@rules_rust//rust/settings:clippy.toml=//$crate:clippy.toml"\n'
    "  else\n"
    '    root_targets+=("//$crate:all")\n'
    "  fi\n"
    "done\n"
    'test "$seen" != " " || { echo "no crate selected for clippy"; exit 1; }\n'
    'if [ "${#root_targets[@]}" -gt 0 ]; then\n'
    '  bazel build "${root_targets[@]}" --config=ci --config=clippy '
    '"--@rules_rust//rust/settings:clippy.toml=//:clippy.toml"\n'
    "fi\n"
)
BAZEL_WINDOWS_CLIPPY_RUN = BAZEL_CLIPPY_RUN.replace(
    "--config=ci --config=clippy ",
    "--config=ci --config=clippy --platforms=@euhedral_build//platforms:windows_x86_64 ",
)


CHECKOUT = {"uses": "actions/checkout@v4", "with": {"persist-credentials": False}}
CANCEL_STEP = ("Cancel the run (gitea)", "Cancel the run (github)")


def steps(doc, job):
    """The job's steps but the last one that cancels the run (`test_a_failed_job_cancels_the_run` pins that one)."""
    return [s for s in doc["jobs"][job]["steps"] if s.get("name") not in CANCEL_STEP]


def local_jobs(doc):
    """The jobs with steps of their own: all of them."""
    return dict(doc["jobs"])


def forge_only(step):
    return step.get("name", "").endswith(("(gitea)", "(github)"))


def shared(doc, job):
    """The steps of `job` both files must have, with every key but the one Gitea-only condition `MERGE_SKIP_IF`."""
    return [
        {k: v for k, v in s.items() if not (k == "if" and v == MERGE_SKIP_IF and doc is GITEA and job == "changes")}
        # every other key: a step that differs in any (`if`, `continue-on-error`, `with`, ...) is not a twin
        for s in steps(doc, job)
        if "uses" not in s and not forge_only(s)
    ]


BUILD_ENV = re.compile(r"RUSTFLAGS|RUSTC\w*|RUSTDOC\w*|CARGO_\w+")


def cargo_test_sets(step, no_run, expand_loops=False, job_env=None):
    """The (command, build set) of each `cargo test` in the step that has `--no-run` (or has not, when `no_run` is
    false). A build set is the profile, the variables that change a build (the job's, the step's and the command's own:
    RUSTFLAGS, CARGO_*, RUSTC*), packages, features and test targets: what cargo keys a build on."""
    text = step.get("run", "")
    if expand_loops:
        # `for crate in A B; do ... done` becomes one copy of the body per crate.
        def copies(m):
            return "\n".join(m[2].replace("$crate", crate) for crate in m[1].split())
        text = re.sub(r"for crate in ([^;\n]+); do\n(.*?)\n\s*done", copies, text, flags=re.DOTALL)
    found = []
    for command in re.split(r"[;\n]|\|\|", text):
        if "cargo test" not in command:
            continue
        before, after = command.split("cargo test", 1)
        args = shlex.split(after)
        args = args[:args.index("--")] if "--" in args else args
        if ("--no-run" in args) != no_run:
            continue
        variables = {**(job_env or {}), **step.get("env", {})}
        for word in shlex.split(before):
            if "=" in word:
                name, value = word.split("=", 1)
                variables[name] = value
        build = {"profile": "dev", "env": tuple(sorted((k, str(v)) for k, v in variables.items() if BUILD_ENV.fullmatch(k))),
                 "packages": [], "features": [], "targets": []}
        taking = {"-p": "packages", "--package": "packages", "--features": "features", "--test": "targets"}
        args_iter = iter(args)
        for arg in args_iter:
            if arg in taking:
                build[taking[arg]].append(next(args_iter))
            elif arg == "--release":
                build["profile"] = "release"
            elif arg == "--lib":
                build["targets"].append("lib")
            elif arg == "--doc":
                build["targets"].append("doc")
            elif arg.startswith("--message-format="):
                continue
            elif arg == "${affected[@]}":
                build["packages"].append("affected")
            elif arg.startswith("-") and arg != "--no-run":
                raise AssertionError(f"unknown cargo test argument {arg!r} in `{command.strip()}`")
        found.append((command.strip(), tuple((k, v if isinstance(v, (str, tuple)) else tuple(sorted(v))) for k, v in sorted(build.items()))))
    return found


def runs(doc, job):
    return [s["run"] for s in steps(doc, job) if "run" in s]


# The one condition Gitea's `changes` steps carry that GitHub's do not: the push merging a pull request skips them.
MERGE_SKIP_IF = "steps.merge.outputs.skip != 'true'"
MERGE_STEP = "Skip the push that merges a pull request (gitea)"
CHECKOUT_STEP = "Check out the commit (gitea)"
MISE_TOOLCHAIN_STEP = "Install the toolchain pinned in mise.toml (gitea)"
MIRI_TOOLCHAIN_STEP = "Install the pinned nightly toolchain with Miri"
MIRI_BUILD_STEP = "Build Miri's sysroot and the tests"
MIRI_PACK_STEP = "Pack the target directory, sysroot, and Cargo registry"
MIRI_UNPACK_STEP = "Unpack the target directory, sysroot, and Cargo registry"
TAR_ABSOLUTE_NAMES = re.compile(r"(?:^|\s)(?:-[a-zA-Z]*P[a-zA-Z]*\b|--absolute-names\b)")
WORKSPACE_ABSOLUTE_GUARD = re.compile(
    r'case "\$GITHUB_WORKSPACE" in /\*\) ;; \*\) (?:(?!;;).)*\bexit 1\s*;;\s*esac'
)
HOME_ABSOLUTE_GUARD = re.compile(
    r'case "\$HOME" in /\*\) ;; \*\) (?:(?!;;).)*\bexit 1\s*;;\s*esac'
)
CARGO_HOME_GUARD = re.compile(
    r'test "\$\{CARGO_HOME:-\}" = "\$HOME/\.cargo" \|\| \{(?:[^}\n]|\$\{[^}\n]*\})*\bexit 1;\s*\}'
)
CARGO_HOME_FALLBACK = re.compile(
    r"(?:^|[;\s])(?:export\s+)?CARGO_HOME=|\$\{CARGO_HOME:?=(?!\})|\$\{CARGO_HOME:?-(?!\}|<unset>\})"
)
REGISTRY_INDEX_GUARD = re.compile(
    r'test -d "\$CARGO_HOME/registry/index" \|\| \{[^}\n]*\bexit 1;\s*\}'
)


def miri_offline_registry_violations(miri_build_job, miri_job):
    """Return offline-registry transfer contract violations for `miri-build` and `miri` (empty when valid)."""
    violations = []

    def step_index(job, name):
        for idx, s in enumerate(job.get("steps", [])):
            if s.get("name") == name:
                return idx, s
        return None, None

    def is_mise_step(step):
        return (
            step.get("name") == MISE_TOOLCHAIN_STEP
            or "mise" in step.get("name", "").lower()
            or "mise env" in step.get("run", "")
        )

    def is_rust_cache_step(step):
        return "rust-cache" in step.get("uses", "")

    tc_indices = {}
    for label, job in (("miri-build", miri_build_job), ("miri", miri_job)):
        job_env = job.get("env")
        if isinstance(job_env, dict) and "CARGO_HOME" in job_env:
            violations.append(f"{label}: job env must not set CARGO_HOME")

        tc_idx, tc = step_index(job, MIRI_TOOLCHAIN_STEP)
        tc_indices[label] = tc_idx
        if tc is None:
            violations.append(f"{label}: missing step {MIRI_TOOLCHAIN_STEP!r}")
            continue
        run = tc.get("run", "")
        export_line = 'echo "CARGO_HOME=$HOME/.cargo" >> "$GITHUB_ENV"'
        if export_line not in run:
            violations.append(f"{label}: toolchain step must export CARGO_HOME=$HOME/.cargo")
        elif "rustup toolchain install" in run and run.index(export_line) < run.index("rustup toolchain install"):
            violations.append(f"{label}: CARGO_HOME=$HOME/.cargo must be exported after rustup toolchain install")

        job_steps = job.get("steps", [])
        for idx, step in enumerate(job_steps):
            if idx != tc_idx and is_mise_step(step) and not (idx < tc_idx):
                violations.append(f"{label}: mise step must run before {MIRI_TOOLCHAIN_STEP!r}")
        for idx, step in enumerate(job_steps[tc_idx:], start=tc_idx):
            step_env = step.get("env")
            if isinstance(step_env, dict) and "CARGO_HOME" in step_env:
                step_label = step.get("name") or step.get("uses") or f"step[{idx}]"
                violations.append(f"{label}: step {step_label!r} env must not set CARGO_HOME")

    build_tc_idx = tc_indices["miri-build"]
    build_idx, build_step = step_index(miri_build_job, MIRI_BUILD_STEP)
    if build_step is None:
        violations.append(f"miri-build: missing step {MIRI_BUILD_STEP!r}")
    pack_idx, pack = step_index(miri_build_job, MIRI_PACK_STEP)
    if pack is None:
        violations.append(f"miri-build: missing step {MIRI_PACK_STEP!r}")

    if build_tc_idx is not None and build_idx is not None and not (build_tc_idx < build_idx):
        violations.append(f"miri-build: {MIRI_TOOLCHAIN_STEP!r} must run before {MIRI_BUILD_STEP!r}")
    if build_idx is not None and pack_idx is not None and not (build_idx < pack_idx):
        violations.append(f"miri-build: {MIRI_BUILD_STEP!r} must run before {MIRI_PACK_STEP!r}")
    if build_tc_idx is not None and pack_idx is not None and not (build_tc_idx < pack_idx):
        violations.append(f"miri-build: {MIRI_TOOLCHAIN_STEP!r} must run before {MIRI_PACK_STEP!r}")
    for idx, step in enumerate(miri_build_job.get("steps", [])):
        if is_rust_cache_step(step):
            if build_tc_idx is not None and not (build_tc_idx < idx):
                violations.append(f"miri-build: rust-cache must run after {MIRI_TOOLCHAIN_STEP!r}")
            if build_idx is not None and not (idx < build_idx):
                violations.append(f"miri-build: rust-cache must run before {MIRI_BUILD_STEP!r}")
            if pack_idx is not None and not (idx < pack_idx):
                violations.append(f"miri-build: rust-cache must run before {MIRI_PACK_STEP!r}")

    if pack is not None:
        run = pack.get("run", "")
        ws_guard = WORKSPACE_ABSOLUTE_GUARD.search(run)
        if not ws_guard:
            violations.append("miri-build: pack step must validate absolute GITHUB_WORKSPACE")
        home_guard = HOME_ABSOLUTE_GUARD.search(run)
        if not home_guard:
            violations.append("miri-build: pack step must validate absolute HOME")
        if CARGO_HOME_FALLBACK.search(run):
            violations.append("miri-build: pack step must not assign or default-fallback CARGO_HOME")
        guard = CARGO_HOME_GUARD.search(run)
        if not guard:
            violations.append("miri-build: pack step must reject CARGO_HOME != $HOME/.cargo")
        if home_guard and guard and home_guard.start() > guard.start():
            violations.append("miri-build: pack step must validate HOME before checking CARGO_HOME")
        idx_guard = REGISTRY_INDEX_GUARD.search(run)
        if not idx_guard:
            violations.append("miri-build: pack step must require $CARGO_HOME/registry/index")
        for member in (
            '"${GITHUB_WORKSPACE#/}/target/miri"',
            '"${HOME#/}/.cache/miri"',
            '"${CARGO_HOME#/}/registry/index"',
        ):
            if member not in run:
                violations.append(f"miri-build: pack step must archive {member}")
        if not re.search(
            r'if \[ -d "\$CARGO_HOME/registry/cache" \]; then\s+paths\+=\("\$\{CARGO_HOME#/\}/registry/cache"\)\s+fi',
            run,
        ):
            violations.append("miri-build: pack step must include registry/cache only when present")
        tar_line = next((line for line in run.splitlines() if line.strip().startswith("tar ")), "")
        if not tar_line:
            violations.append("miri-build: pack step must run tar")
        else:
            tar_pos = run.index(tar_line)
            if TAR_ABSOLUTE_NAMES.search(tar_line):
                violations.append("miri-build: pack tar must not pass -P/--absolute-names")
            if ws_guard and ws_guard.start() > tar_pos:
                violations.append("miri-build: pack step must validate GITHUB_WORKSPACE before tar")
            if home_guard and home_guard.start() > tar_pos:
                violations.append("miri-build: pack step must validate HOME before tar")
            if guard and guard.start() > tar_pos:
                violations.append("miri-build: pack step must check CARGO_HOME before tar")
            if idx_guard and idx_guard.start() > tar_pos:
                violations.append("miri-build: pack step must check $CARGO_HOME/registry/index before tar")

    miri_tc_idx = tc_indices["miri"]
    unpack_idx, unpack = step_index(miri_job, MIRI_UNPACK_STEP)
    if unpack is None:
        violations.append(f"miri: missing step {MIRI_UNPACK_STEP!r}")
    miri_idx, miri_step = step_index(miri_job, "Miri")
    if miri_step is None:
        violations.append("miri: missing step 'Miri'")

    if miri_tc_idx is not None and unpack_idx is not None and not (miri_tc_idx < unpack_idx):
        violations.append(f"miri: {MIRI_TOOLCHAIN_STEP!r} must run before {MIRI_UNPACK_STEP!r}")
    if unpack_idx is not None and miri_idx is not None and not (unpack_idx < miri_idx):
        violations.append(f"miri: {MIRI_UNPACK_STEP!r} must run before 'Miri'")
    if miri_tc_idx is not None and miri_idx is not None and not (miri_tc_idx < miri_idx):
        violations.append(f"miri: {MIRI_TOOLCHAIN_STEP!r} must run before 'Miri'")

    if unpack is not None:
        run = unpack.get("run", "")
        home_guard = HOME_ABSOLUTE_GUARD.search(run)
        if not home_guard:
            violations.append("miri: unpack step must validate absolute HOME")
        if CARGO_HOME_FALLBACK.search(run):
            violations.append("miri: unpack step must not assign or default-fallback CARGO_HOME")
        guard = CARGO_HOME_GUARD.search(run)
        if not guard:
            violations.append("miri: unpack step must reject CARGO_HOME != $HOME/.cargo")
        if home_guard and guard and home_guard.start() > guard.start():
            violations.append("miri: unpack step must validate HOME before checking CARGO_HOME")
        tar_line = next((line for line in run.splitlines() if line.strip().startswith("tar ")), "")
        if not tar_line:
            violations.append("miri: unpack step must run tar")
        else:
            tar_pos = run.index(tar_line)
            if "--no-same-owner" not in tar_line:
                violations.append("miri: unpack tar must pass --no-same-owner")
            if TAR_ABSOLUTE_NAMES.search(tar_line):
                violations.append("miri: unpack tar must not pass -P/--absolute-names")
            if home_guard and home_guard.start() > tar_pos:
                violations.append("miri: unpack step must validate HOME before tar")
            if guard and guard.start() > tar_pos:
                violations.append("miri: unpack step must check CARGO_HOME before tar")
        if 'test "$built" = "$(git rev-parse HEAD)"' not in run:
            violations.append("miri: unpack step must verify built-from-commit matches HEAD")
        idx_guard = REGISTRY_INDEX_GUARD.search(run)
        if not idx_guard or (tar_line and idx_guard.start() < run.index(tar_line)):
            violations.append("miri: unpack step must verify $CARGO_HOME/registry/index after tar")

    if miri_step is not None:
        offline = miri_step.get("env", {}).get("CARGO_NET_OFFLINE")
        if not isinstance(offline, str) or offline != "true":
            violations.append(f"miri: Miri step must set env.CARGO_NET_OFFLINE to 'true' (got {offline!r})")

    return violations


class Twins(unittest.TestCase):
    def test_the_name_and_the_gate_job_are_fixed(self):
        # The required check is `ci / ci-ok (pull_request)`: renaming either silently unrequires it.
        for doc in (GITEA, GITHUB):
            self.assertEqual(doc["name"], "ci")
            self.assertIn("ci-ok", doc["jobs"])

    def test_the_shared_jobs_have_the_same_steps_in_the_same_order(self):
        for job in TWIN_JOBS:
            self.assertEqual(shared(GITEA, job), shared(GITHUB, job), job)

    def test_both_files_have_the_shared_jobs(self):
        for job in TWIN_JOBS:
            self.assertIn(job, GITEA["jobs"])
            self.assertIn(job, GITHUB["jobs"])

    def test_the_jobs_that_exist_in_one_file_only(self):
        self.assertEqual(set(GITEA["jobs"]) - set(GITHUB["jobs"]), {"workflows", "check-repo", "device-bazel", "windows-bazel"})
        self.assertEqual(set(GITHUB["jobs"]) - set(GITEA["jobs"]), {"bazel-windows"})

    def test_a_forge_only_step_is_in_its_own_forge(self):
        for doc, other in ((GITEA, "(github)"), (GITHUB, "(gitea)")):
            for job, body in local_jobs(doc).items():
                for s in body["steps"]:
                    self.assertFalse(s.get("name", "").endswith(other), f"{job}: {s.get('name')}")

    def test_the_github_only_steps_never_reach_gitea(self):
        # Dropping the preinstalled stable toolchain would uninstall it from the rustup directory the runners share.
        text = json.dumps(GITEA)
        for banned in ("Drop the preinstalled stable", "rustup toolchain uninstall", "rust-cache", "builtin:"):
            self.assertNotIn(banned, text)

    def test_the_changes_outputs_are_the_same_set_and_every_use_is_declared(self):
        self.assertEqual(set(GITEA["jobs"]["changes"]["outputs"]), set(GITHUB["jobs"]["changes"]["outputs"]))
        for doc in (GITEA, GITHUB):
            declared = set(doc["jobs"]["changes"]["outputs"])
            used = set(CHANGES_OUTPUT.findall(json.dumps(doc["jobs"])))
            self.assertLessEqual(used, declared)

    def test_every_crate_has_an_output(self):
        # Every workspace crate the script names has the output a job could read.
        crates = {
            "euhedral_" + n for n in
            ["data_structures", "hashing", "hardware_utils", "core", "graph", "io", "memory", "net", "gpu", "media", "benchmarks"]
        }
        for doc in (GITEA, GITHUB):
            self.assertTrue(crates <= set(doc["jobs"]["changes"]["outputs"]))

    def test_a_manual_run_takes_no_inputs(self):
        for doc in (GITEA, GITHUB):
            self.assertNotIn("inputs", doc["on"]["workflow_dispatch"] or {})
        self.assertNotRegex(json.dumps([GITEA, GITHUB]), r"inputs\.|only_os|proxy_id")

    def test_the_script_tests_run_in_both_files(self):
        for doc in (GITEA, GITHUB):
            text = "\n".join(runs(doc, "changes"))
            for test in ["test_affected", "test_miri_build", "test_workflow_twins", "test_changelog_index",
                         "test_check_vendored_module", "test_publish_wiki", "test_merge_push"]:
                self.assertIn(f"scripts/ci/{test}.py", text)
            for removed in ("test_device_check", "test_device_binaries"):
                self.assertNotIn(removed, text)

    def test_a_push_diffs_against_the_commit_before_it(self):
        # `before` is the commit main was at, so this is the base; no merge base (main only moves forward). An all-zero
        # `before` (a new branch) and a manual run with no base run everything.
        for doc in (GITEA, GITHUB):
            step = next(s for s in steps(doc, "changes") if s.get("id") == "affected")
            self.assertEqual(step["env"]["BEFORE"], "${{ github.event.before }}")
            run = step["run"]
            self.assertIn('push)', run)
            self.assertIn('--base "$BEFORE" --head HEAD --github-output', run)
            self.assertNotIn('--base "$BEFORE" --head HEAD --merge-base', run)
            self.assertIn('--base "origin/$DEFAULT_BRANCH" --head HEAD --merge-base', run)
            self.assertIn("--all", run)

    def test_a_pull_request_is_selected_against_the_default_branch_and_its_scripts(self):
        # A stacked PR's base is another PR's branch: selection compares with the default branch, so the run covers the stack.
        for doc in (GITEA, GITHUB):
            job = steps(doc, "changes")
            self.assertNotIn("github.base_ref", repr(job))
            affected = next(s for s in job if s.get("id") == "affected")
            self.assertEqual(affected["env"]["DEFAULT_BRANCH"], "${{ github.event.repository.default_branch }}")
            self.assertNotIn("BASE_REF", affected["env"])
            text = re.search(r"pull_request\)(.*?);;", affected["run"], re.DOTALL).group(1)
            self.assertIn('/usr/bin/git show "origin/$DEFAULT_BRANCH:scripts/ci/affected.py" > "$base_scripts/affected.py"', text)
            self.assertIn('--base "origin/$DEFAULT_BRANCH" --head HEAD --merge-base', text)

    def test_a_pull_request_is_selected_by_the_default_branchs_scripts_only(self):
        # The pull request's own code must not run before the selection, nor be the selection script: it could select nothing.
        in_checkout = re.compile(r"python3 -I (?:\./)?scripts/ci/\S+\.py")
        for doc in (GITEA, GITHUB):
            job = steps(doc, "changes")
            chosen = [s.get("id") for s in job].index("affected")
            for step in job[:chosen]:
                # Only steps that run no code of the checkout (or are skipped on a pull request) come first.
                if "run" in step and step.get("if") != "github.event_name != 'pull_request'":
                    self.assertNotRegex(step["run"], r"scripts/ci/|\./", step.get("name"))
            for step in job[chosen + 1:]:
                self.assertNotEqual(step.get("id"), "merge")
            text = re.search(r"pull_request\)(.*?);;", job[chosen]["run"], re.DOTALL).group(1)
            self.assertIn('/usr/bin/git show "origin/$DEFAULT_BRANCH:scripts/ci/affected.py" > "$base_scripts/affected.py"', text)
            self.assertIn('/usr/bin/python3 -I "$base_scripts/affected.py"', text)
            self.assertIsNone(in_checkout.search(text))
            self.assertNotIn("mktemp", text)
            test_step = next(s for s in job if s.get("name") == "Test the scripts")
            self.assertGreater(job.index(test_step), chosen)
        merge = next(s for s in steps(GITEA, "changes") if s.get("id") == "merge")
        self.assertEqual(merge["if"], "github.event_name != 'pull_request'")

    def test_the_lock_scanner_runs_when_any_crate_changes_or_on_comment_only_changes(self):
        # When `any` is true, `bazel test //... --config=ci` runs `//euhedral-core:lock_scanner_test` and
        # `//euhedral-hashing:verus_trust_test`; when only comments changed (`any != 'true' && lint_any == 'true'`),
        # `bazel` runs both explicitly, so a comment in a vendored Verus file still meets its pinned hash.
        for doc in (GITEA, GITHUB):
            scanner = [s for s in steps(doc, "bazel") if "lock_scanner_test" in s.get("run", "") and not forge_only(s)]
            self.assertEqual(len(scanner), 1)
            self.assertEqual(scanner[0]["if"], "needs.changes.outputs.any != 'true' && needs.changes.outputs.lint_any == 'true'")
            self.assertEqual(scanner[0]["run"], "bazel test //euhedral-core:lock_scanner_test //euhedral-hashing:verus_trust_test --config=ci")
            bazel_test = step(doc, "bazel", "Bazel test")
            self.assertEqual(bazel_test["if"], "needs.changes.outputs.any == 'true'")
            self.assertEqual(bazel_test["run"], "bazel test //... --config=ci")

    def test_the_matrix_reaches_the_build_through_the_environment(self):
        # A shard's commands can hold an apostrophe: interpolated into a script it would end a quote.
        for doc in (GITEA, GITHUB):
            self.assertEqual(doc["jobs"]["miri-build"]["env"]["MATRIX"], "${{ needs.changes.outputs.miri_matrix }}")
            for job, body in local_jobs(doc).items():
                for s in body["steps"]:
                    self.assertNotIn("miri_matrix", s.get("run", ""), job)

    def test_the_miri_matrix_is_dynamic_and_guarded(self):
        miri = GITEA["jobs"]["miri"]
        self.assertEqual(miri["strategy"]["matrix"], "${{ fromJSON(needs.changes.outputs.miri_matrix) }}")
        self.assertNotIn("fail-fast", miri["strategy"])
        # An empty matrix fails the job, so the job must be skipped before the matrix expands.
        self.assertEqual(miri["if"], "needs.changes.outputs.miri == 'true'")
        self.assertEqual(miri["needs"], ["changes", "miri-build"])

    def test_miri_shards_transfer_the_cargo_registry_and_run_offline(self):
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            self.assertEqual(
                miri_offline_registry_violations(doc["jobs"]["miri-build"], doc["jobs"]["miri"]),
                [],
                name,
            )

    def test_miri_offline_registry_rejects_weakened_isolation_and_offline_enforcement(self):
        base_build = copy.deepcopy(GITEA["jobs"]["miri-build"])
        base_miri = copy.deepcopy(GITEA["jobs"]["miri"])
        gh_build = copy.deepcopy(GITHUB["jobs"]["miri-build"])
        gh_miri = copy.deepcopy(GITHUB["jobs"]["miri"])
        self.assertEqual(miri_offline_registry_violations(base_build, base_miri), [])
        self.assertEqual(miri_offline_registry_violations(gh_build, gh_miri), [])

        def find_step(job, name):
            return next(s for s in job["steps"] if s.get("name") == name)

        def find_index(job, predicate):
            return next(i for i, s in enumerate(job["steps"]) if predicate(s))

        def swap_steps(job, pred_a, pred_b):
            i = find_index(job, pred_a)
            j = find_index(job, pred_b)
            job["steps"][i], job["steps"][j] = job["steps"][j], job["steps"][i]

        def replace_run(job, name, old, new):
            step = find_step(job, name)
            self.assertIn(old, step["run"], f"{name}: missing {old!r}")
            step["run"] = step["run"].replace(old, new, 1)

        def prepend_run(job, name, prefix):
            step = find_step(job, name)
            step["run"] = prefix + step["run"]

        cases = [
            (
                "missing CARGO_NET_OFFLINE on Miri step",
                lambda b, m: find_step(m, "Miri").pop("env"),
                "CARGO_NET_OFFLINE",
            ),
            (
                "CARGO_NET_OFFLINE set to false",
                lambda b, m: find_step(m, "Miri")["env"].__setitem__("CARGO_NET_OFFLINE", "false"),
                "CARGO_NET_OFFLINE",
            ),
            (
                "CARGO_NET_OFFLINE set to YAML boolean instead of string",
                lambda b, m: find_step(m, "Miri")["env"].__setitem__("CARGO_NET_OFFLINE", True),
                "CARGO_NET_OFFLINE",
            ),
            (
                "missing private CARGO_HOME export in miri-build",
                lambda b, m: replace_run(
                    b, MIRI_TOOLCHAIN_STEP, 'echo "CARGO_HOME=$HOME/.cargo" >> "$GITHUB_ENV"\n', ""
                ),
                "miri-build: toolchain step must export CARGO_HOME=$HOME/.cargo",
            ),
            (
                "missing private CARGO_HOME export in miri",
                lambda b, m: replace_run(
                    m, MIRI_TOOLCHAIN_STEP, 'echo "CARGO_HOME=$HOME/.cargo" >> "$GITHUB_ENV"\n', ""
                ),
                "miri: toolchain step must export CARGO_HOME=$HOME/.cargo",
            ),
            (
                "CARGO_HOME exported before rustup toolchain install",
                lambda b, m: (
                    replace_run(b, MIRI_TOOLCHAIN_STEP, 'echo "CARGO_HOME=$HOME/.cargo" >> "$GITHUB_ENV"\n', ""),
                    prepend_run(b, MIRI_TOOLCHAIN_STEP, 'echo "CARGO_HOME=$HOME/.cargo" >> "$GITHUB_ENV"\n'),
                ),
                "after rustup toolchain install",
            ),
            (
                "missing CARGO_HOME guard in pack",
                lambda b, m: replace_run(
                    b,
                    MIRI_PACK_STEP,
                    'test "${CARGO_HOME:-}" = "$HOME/.cargo" || '
                    '{ echo "CARGO_HOME must be $HOME/.cargo, got ${CARGO_HOME:-<unset>}"; exit 1; }\n',
                    "",
                ),
                "pack step must reject CARGO_HOME != $HOME/.cargo",
            ),
            (
                "CARGO_HOME fallback assignment in pack",
                lambda b, m: prepend_run(b, MIRI_PACK_STEP, 'CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"\n'),
                "pack step must not assign or default-fallback CARGO_HOME",
            ),
            (
                "intermediate cargo_home fallback variable in pack",
                lambda b, m: replace_run(
                    b,
                    MIRI_PACK_STEP,
                    'test "${CARGO_HOME:-}" = "$HOME/.cargo" || '
                    '{ echo "CARGO_HOME must be $HOME/.cargo, got ${CARGO_HOME:-<unset>}"; exit 1; }\n',
                    'cargo_home="${CARGO_HOME:-$HOME/.cargo}"\n'
                    'test "$cargo_home" = "$HOME/.cargo" || '
                    '{ echo "CARGO_HOME must be $HOME/.cargo, got $cargo_home"; exit 1; }\n',
                ),
                "pack step must reject CARGO_HOME != $HOME/.cargo",
            ),
            (
                "missing absolute-HOME guard in pack",
                lambda b, m: replace_run(
                    b,
                    MIRI_PACK_STEP,
                    'case "$HOME" in /*) ;; *) echo "HOME must be absolute, got ${HOME:-<unset>}"; exit 1 ;; esac\n',
                    "",
                ),
                "pack step must validate absolute HOME",
            ),
            (
                "missing registry/index existence guard in pack",
                lambda b, m: replace_run(
                    b,
                    MIRI_PACK_STEP,
                    'test -d "$CARGO_HOME/registry/index" || '
                    '{ echo "missing Cargo registry index at $CARGO_HOME/registry/index"; exit 1; }\n',
                    "",
                ),
                "pack step must require $CARGO_HOME/registry/index",
            ),
            (
                "unconditional registry/cache in pack",
                lambda b, m: replace_run(
                    b,
                    MIRI_PACK_STEP,
                    'if [ -d "$CARGO_HOME/registry/cache" ]; then\n'
                    '  paths+=("${CARGO_HOME#/}/registry/cache")\n'
                    "fi\n",
                    'paths+=("${CARGO_HOME#/}/registry/cache")\n',
                ),
                "pack step must include registry/cache only when present",
            ),
            (
                "missing absolute-HOME guard in unpack",
                lambda b, m: replace_run(
                    m,
                    MIRI_UNPACK_STEP,
                    'case "$HOME" in /*) ;; *) echo "HOME must be absolute, got ${HOME:-<unset>}"; exit 1 ;; esac\n',
                    "",
                ),
                "unpack step must validate absolute HOME",
            ),
            (
                "missing CARGO_HOME guard in unpack",
                lambda b, m: replace_run(
                    m,
                    MIRI_UNPACK_STEP,
                    'test "${CARGO_HOME:-}" = "$HOME/.cargo" || '
                    '{ echo "CARGO_HOME must be $HOME/.cargo, got ${CARGO_HOME:-<unset>}"; exit 1; }\n',
                    "",
                ),
                "unpack step must reject CARGO_HOME != $HOME/.cargo",
            ),
            (
                "CARGO_HOME fallback assignment in unpack",
                lambda b, m: prepend_run(m, MIRI_UNPACK_STEP, 'CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"\n'),
                "unpack step must not assign or default-fallback CARGO_HOME",
            ),
            (
                "missing --no-same-owner on tar unpack",
                lambda b, m: replace_run(m, MIRI_UNPACK_STEP, "--no-same-owner ", ""),
                "unpack tar must pass --no-same-owner",
            ),
            (
                "tar -P passed in unpack",
                lambda b, m: replace_run(m, MIRI_UNPACK_STEP, "-xf ", "-P -xf "),
                "must not pass -P/--absolute-names",
            ),
            (
                "tar -xPf passed in unpack",
                lambda b, m: replace_run(m, MIRI_UNPACK_STEP, "-xf ", "-xPf "),
                "must not pass -P/--absolute-names",
            ),
            (
                "tar -Pxf passed in unpack",
                lambda b, m: replace_run(m, MIRI_UNPACK_STEP, "-xf ", "-Pxf "),
                "must not pass -P/--absolute-names",
            ),
            (
                "tar -cPf passed in pack",
                lambda b, m: replace_run(b, MIRI_PACK_STEP, "-cf ", "-cPf "),
                "must not pass -P/--absolute-names",
            ),
            (
                "missing post-unpack registry/index guard",
                lambda b, m: replace_run(
                    m,
                    MIRI_UNPACK_STEP,
                    'test -d "$CARGO_HOME/registry/index" || '
                    '{ echo "missing Cargo registry index at $CARGO_HOME/registry/index after unpack"; exit 1; }\n',
                    "",
                ),
                "unpack step must verify $CARGO_HOME/registry/index after tar",
            ),
            (
                "misordered steps: mise after toolchain in miri-build",
                lambda b, m: swap_steps(
                    b, lambda s: s.get("name") == MISE_TOOLCHAIN_STEP, lambda s: s.get("name") == MIRI_TOOLCHAIN_STEP
                ),
                "miri-build: mise step must run before",
            ),
            (
                "misordered steps: Build before toolchain in miri-build",
                lambda b, m: swap_steps(
                    b, lambda s: s.get("name") == MIRI_TOOLCHAIN_STEP, lambda s: s.get("name") == MIRI_BUILD_STEP
                ),
                f"miri-build: {MIRI_TOOLCHAIN_STEP!r} must run before {MIRI_BUILD_STEP!r}",
            ),
            (
                "misordered steps: Pack before Build in miri-build",
                lambda b, m: swap_steps(
                    b, lambda s: s.get("name") == MIRI_BUILD_STEP, lambda s: s.get("name") == MIRI_PACK_STEP
                ),
                f"miri-build: {MIRI_BUILD_STEP!r} must run before {MIRI_PACK_STEP!r}",
            ),
            (
                "misordered steps: mise after toolchain in miri",
                lambda b, m: swap_steps(
                    m, lambda s: s.get("name") == MISE_TOOLCHAIN_STEP, lambda s: s.get("name") == MIRI_TOOLCHAIN_STEP
                ),
                "miri: mise step must run before",
            ),
            (
                "misordered steps: Unpack before toolchain in miri",
                lambda b, m: swap_steps(
                    m, lambda s: s.get("name") == MIRI_TOOLCHAIN_STEP, lambda s: s.get("name") == MIRI_UNPACK_STEP
                ),
                f"miri: {MIRI_TOOLCHAIN_STEP!r} must run before {MIRI_UNPACK_STEP!r}",
            ),
            (
                "misordered steps: Miri before Unpack in miri",
                lambda b, m: swap_steps(
                    m, lambda s: s.get("name") == MIRI_UNPACK_STEP, lambda s: s.get("name") == "Miri"
                ),
                f"miri: {MIRI_UNPACK_STEP!r} must run before 'Miri'",
            ),
            (
                "job env CARGO_HOME override in miri-build",
                lambda b, m: b["env"].__setitem__("CARGO_HOME", "/cache/cargo"),
                "miri-build: job env must not set CARGO_HOME",
            ),
            (
                "job env CARGO_HOME override in miri",
                lambda b, m: m["env"].__setitem__("CARGO_HOME", "/cache/cargo"),
                "miri: job env must not set CARGO_HOME",
            ),
            (
                "step env CARGO_HOME override on toolchain step in miri-build",
                lambda b, m: find_step(b, MIRI_TOOLCHAIN_STEP).__setitem__("env", {"CARGO_HOME": "/cache/cargo"}),
                f"miri-build: step {MIRI_TOOLCHAIN_STEP!r} env must not set CARGO_HOME",
            ),
            (
                "step env CARGO_HOME override on Pack step in miri-build",
                lambda b, m: find_step(b, MIRI_PACK_STEP).__setitem__("env", {"CARGO_HOME": "/cache/cargo"}),
                f"miri-build: step {MIRI_PACK_STEP!r} env must not set CARGO_HOME",
            ),
            (
                "step env CARGO_HOME override on Miri step in miri",
                lambda b, m: find_step(m, "Miri")["env"].__setitem__("CARGO_HOME", "/cache/cargo"),
                "miri: step 'Miri' env must not set CARGO_HOME",
            ),
        ]

        for desc, mutate, expected in cases:
            with self.subTest(desc):
                b = copy.deepcopy(base_build)
                m = copy.deepcopy(base_miri)
                mutate(b, m)
                violations = miri_offline_registry_violations(b, m)
                self.assertTrue(any(expected in v for v in violations), f"{desc}: expected {expected!r} in {violations}")

        github_cases = [
            (
                "misordered steps: rust-cache before toolchain in GitHub miri-build",
                lambda b, m: swap_steps(
                    b,
                    lambda s: s.get("name") == MIRI_TOOLCHAIN_STEP,
                    lambda s: "rust-cache" in s.get("uses", ""),
                ),
                f"miri-build: rust-cache must run after {MIRI_TOOLCHAIN_STEP!r}",
            ),
            (
                "misordered steps: rust-cache after Build in GitHub miri-build",
                lambda b, m: swap_steps(
                    b,
                    lambda s: "rust-cache" in s.get("uses", ""),
                    lambda s: s.get("name") == MIRI_BUILD_STEP,
                ),
                f"miri-build: rust-cache must run before {MIRI_BUILD_STEP!r}",
            ),
        ]

        for desc, mutate, expected in github_cases:
            with self.subTest(desc):
                b = copy.deepcopy(gh_build)
                m = copy.deepcopy(gh_miri)
                mutate(b, m)
                violations = miri_offline_registry_violations(b, m)
                self.assertTrue(any(expected in v for v in violations), f"{desc}: expected {expected!r} in {violations}")


class Gitea(unittest.TestCase):
    def test_a_lint_only_change_runs_lint_checks_and_no_test_job(self):
        # A comment-only change publishes `lint_*` outputs, `any` false, and no crate output: only `cargo-checks`,
        # `bazel`, and the Windows Bazel job read `lint_any`. Every test step in those jobs (other than the lock
        # scanner and `--no-run` loom compiles) is gated on `any == 'true'`, and none of `bazel-release`,
        # `device-bazel`, `check-repo`, or Miri runs.
        for doc, lint_jobs in (
            (GITEA, {"cargo-checks", "bazel", "windows-bazel"}),
            (GITHUB, {"cargo-checks", "bazel", "bazel-windows"}),
        ):
            for job, body in doc["jobs"].items():
                if job == "changes":
                    continue
                reads_lint = "lint_" in json.dumps({k: v for k, v in body.items() if k != "steps"})
                self.assertEqual(reads_lint, job in lint_jobs, job)
            # `bazel-release` requires `any == 'true'` and never reads `lint_any`, so comment-only changes skip it.
            self.assertEqual(doc["jobs"]["bazel-release"]["if"], BAZEL_RELEASE_IF)
            self.assertNotIn("lint_", json.dumps(doc["jobs"]["bazel-release"]))
            for job in lint_jobs:
                self.assertEqual(doc["jobs"][job]["needs"], "changes", job)
                self.assertEqual(doc["jobs"][job]["if"], ANY_OR_LINT, job)
                self.assertIn(job, doc["jobs"]["ci-ok"]["needs"], job)
                for s in steps(doc, job):
                    cmd = s.get("run", "")
                    cond = s.get("if", "")
                    if "needs.changes.outputs.any == 'true'" in cond:
                        continue
                    # Steps that can run when `any != 'true'` never execute unit/integration/loom tests
                    # (except lock_scanner_test, verus_trust_test and --no-run loom compiles).
                    filtered = cmd.replace("bazel test //euhedral-core:lock_scanner_test //euhedral-hashing:verus_trust_test --config=ci", "")
                    filtered = "\n".join(line for line in filtered.splitlines() if "--no-run" not in line)
                    for banned in ("cargo test", "bazel test", "miri", "nextest"):
                        self.assertNotIn(banned, filtered, f"{job}: {s.get('name')}")
            cargo_cmds = "\n".join(runs(doc, "cargo-checks"))
            for wanted in ("cargo fmt --all --check", "cargo doc --no-deps", "--cfg loom"):
                self.assertIn(wanted, cargo_cmds)
            bazel_cmds = "\n".join(runs(doc, "bazel"))
            for wanted in ("--config=clippy", "//euhedral-core:lock_scanner_test", "//euhedral-hashing:verus_trust_test"):
                self.assertIn(wanted, bazel_cmds)

    def test_it_runs_for_pull_requests_and_pushes_to_main(self):
        on = GITEA["on"]
        self.assertIn("pull_request", on)
        self.assertEqual(on["push"], {"branches": ["main"]})
        self.assertIn("workflow_dispatch", on)

    def test_a_pull_request_run_is_cancelled_by_a_newer_push_and_a_push_to_main_is_not(self):
        self.assertEqual(GITEA["concurrency"]["cancel-in-progress"], "${{ github.event_name == 'pull_request' }}")
        # A push to main has a group of its own (its commit): a newer queued run must not replace a pending one.
        self.assertEqual(
            GITEA["concurrency"]["group"],
            "ci-${{ github.event_name == 'pull_request' && github.ref || github.sha }}",
        )

    def test_a_failed_job_cancels_the_run(self):
        # The runner cancels a failed run from the host, so no Linux job of the Gitea file has a cancel step of its own.
        # The Windows jobs keep theirs until their VM image is rebuilt. `ci-ok` still reports the cancelled run as failed
        # (`test_ci_ok_fails_on_failure_or_cancelled_only`).
        url = "${{ github.server_url }}/api/v1/repos/${{ github.repository }}/actions/runs/${{ github.run_id }}"
        for job, body in GITEA["jobs"].items():
            if body["runs-on"] != WINDOWS_LABEL:
                self.assertNotIn(CANCEL_STEP[0], [s.get("name") for s in body["steps"]], job)
                continue
            last = body["steps"][-1]
            self.assertEqual(last["name"], CANCEL_STEP[0], job)
            self.assertEqual(last.get("if"), "failure()", job)
            self.assertEqual(last["env"]["GITEA_TOKEN"], "${{ github.token }}", job)
            self.assertEqual(last["env"]["RUN_URL"], url, job)
            self.assertRegex(last["run"], r'curl -fsS --max-time 30 -X POST -H "Authorization: token \$GITEA_TOKEN" "\$RUN_URL/cancel"\s*$', job)
            self.assertIsNone(last["env"].get("PATH"), job)
        for job, body in GITHUB["jobs"].items():
            if job == "ci-ok":
                continue
            last = body["steps"][-1]
            self.assertEqual(last["name"], CANCEL_STEP[1], job)
            self.assertEqual(last["if"], "failure()", job)
            self.assertEqual(last["env"], {"GH_TOKEN": "${{ github.token }}"}, job)
            self.assertEqual(last["run"], 'gh run cancel "$GITHUB_RUN_ID" --repo "$GITHUB_REPOSITORY"', job)
        for doc in (GITEA, GITHUB):
            self.assertEqual(doc["permissions"], {"contents": "read", "actions": "write"})

    def test_no_job_or_step_may_fail_without_failing_the_run(self):
        self.assertNotIn("continue-on-error", json.dumps(GITEA))

    def test_every_job_has_exactly_these_keys_and_conditions(self):
        keys = {
            "changes": {"runs-on", "defaults", "env", "outputs", "steps"},
            "workflows": {"if", "runs-on", "env", "steps"},
            "cargo-checks": {"needs", "if", "runs-on", "defaults", "env", "steps"},
            "check-repo": {"needs", "if", "runs-on", "defaults", "env", "steps"},
            "bazel": {"needs", "if", "runs-on", "defaults", "env", "steps"},
            "bazel-release": {"needs", "if", "runs-on", "defaults", "env", "steps"},
            "device-bazel": {"needs", "if", "runs-on", "defaults", "env", "steps"},
            "miri-build": {"needs", "if", "runs-on", "env", "steps"},
            "miri": {"name", "needs", "if", "strategy", "runs-on", "env", "steps"},
            "verus": {"needs", "if", "strategy", "runs-on", "defaults", "env", "steps"},
            "windows-bazel": {"needs", "if", "runs-on", "defaults", "steps"},
            "ci-ok": {"needs", "if", "runs-on", "env", "steps"},
        }
        self.assertEqual({j: set(b) for j, b in GITEA["jobs"].items()}, keys)
        conditions = {
            "workflows": "github.event_name == 'pull_request'",
            "cargo-checks": ANY_OR_LINT,
            "check-repo": "needs.changes.outputs.any == 'true'",
            "bazel": ANY_OR_LINT,
            "bazel-release": BAZEL_RELEASE_IF,
            "device-bazel": "needs.changes.outputs.euhedral_memory == 'true' || needs.changes.outputs.euhedral_gpu == 'true' || needs.changes.outputs.euhedral_media == 'true'",
            "miri-build": "needs.changes.outputs.miri == 'true'",
            "miri": "needs.changes.outputs.miri == 'true'",
            "verus": "needs.changes.outputs.proofs == 'true'",
            "windows-bazel": ANY_OR_LINT,
            "ci-ok": "always()",
        }
        self.assertEqual({j: b["if"] for j, b in GITEA["jobs"].items() if "if" in b}, conditions)

    def test_a_push_that_merges_a_pull_request_skips_every_step_after_the_decision(self):
        changes = steps(GITEA, "changes")
        names = [s.get("name") for s in changes]
        decision = names.index(MERGE_STEP)
        self.assertEqual(changes[decision]["id"], "merge")
        self.assertIn("merge_push.py", changes[decision]["run"])
        self.assertEqual(changes[decision]["env"], {
            "PATH": "/usr/bin:/bin",  # the token is in this step's environment: the image's interpreter, isolated
            "GITEA_TOKEN": "${{ github.token }}",
            "API_URL": "${{ github.server_url }}/api/v1",
            "BEFORE": "${{ github.event.before }}",
        })
        self.assertTrue(changes[decision]["run"].startswith("/usr/bin/python3 -I "))
        # Only the checkout comes before it; every later step waits on the decision, and `any` is `false` when it skips.
        self.assertEqual(names[:decision], [CHECKOUT_STEP])
        for s in changes[decision + 1:]:
            self.assertEqual(s.get("if"), MERGE_SKIP_IF, s.get("name"))
        # A skip publishes every output as a run affecting nothing does: the `merge` step's value, else `affected`'s.
        for name, value in GITEA["jobs"]["changes"]["outputs"].items():
            if name == "proofs":
                self.assertEqual(value, "${{ steps.merge.outputs.proofs || (steps.affected.outputs.euhedral_ingest_proofs "
                                        "== 'true' && 'true' || steps.affected.outputs.euhedral_core) }}")
            else:
                self.assertEqual(value, f"${{{{ steps.merge.outputs.{name} || steps.affected.outputs.{name} }}}}")
        self.assertNotIn("steps.merge", json.dumps(GITHUB["jobs"]["changes"]))
        self.assertNotIn(MERGE_STEP, json.dumps(GITHUB["jobs"]["changes"]))

    def test_ci_ok_fails_when_changes_published_nothing(self):
        # If `changes` passed but its outputs did not arrive, every later job is skipped: not a pass.
        for doc in (GITEA, GITHUB):
            self.assertIn("changes", doc["jobs"]["ci-ok"]["needs"])
            step = steps(doc, "ci-ok")[0]
            self.assertEqual(step["env"]["ANY"], "${{ needs.changes.outputs.any }}")
            self.assertRegex(step["run"], r'case "\$ANY" in\s+true\|false\) ;;\s+\*\) [^\n]*exit 1 ;;')

    def test_a_change_that_affects_nothing_still_passes(self):
        # Every job but the first and the gate is gated on what `changes` found (or is the workflow lint).
        for job, body in GITEA["jobs"].items():
            if job in ("changes", "ci-ok"):
                continue
            if job == "workflows":
                self.assertEqual(body["if"], "github.event_name == 'pull_request'")
            else:
                self.assertIn("needs.changes.outputs", body["if"], job)
                self.assertIn("changes", body["needs"], job)
        ok = GITEA["jobs"]["ci-ok"]
        self.assertEqual(ok["if"], "always()")
        self.assertEqual(set(ok["needs"]), set(GITEA["jobs"]) - {"ci-ok"})

    def test_ci_ok_fails_on_failure_or_cancelled_only(self):
        step = steps(GITEA, "ci-ok")[0]
        self.assertEqual(step["env"]["RESULTS"], "${{ join(needs.*.result, ' ') }}")
        self.assertIn('*" failure "*|*" cancelled "*) exit 1', step["run"])
        self.assertNotIn("skipped", step["run"])

    def test_cargo_checks_is_slim_linux_only_and_has_no_redundant_cargo_steps(self):
        self.assertEqual(GITEA["jobs"]["cargo-checks"]["if"], ANY_OR_LINT)
        self.assertEqual(GITEA["jobs"]["cargo-checks"]["needs"], "changes")
        self.assertEqual(GITEA["jobs"]["cargo-checks"]["runs-on"], "arbiter-docker")
        self.assertEqual(GITHUB["jobs"]["cargo-checks"]["runs-on"], "ubuntu-latest")
        self.assertNotIn("strategy", GITHUB["jobs"]["cargo-checks"])
        for doc in (GITEA, GITHUB):
            self.assertNotIn("workspace", doc["jobs"])
            self.assertNotIn("lint", doc["jobs"])
            commands = "\n".join(runs(doc, "cargo-checks"))
            self.assertNotIn("cargo clippy", commands)
            self.assertNotIn("x86_64-pc-windows-gnu", commands)
            self.assertNotIn("device_binaries", commands)
            self.assertIn("cargo fmt --all --check", commands)
            self.assertIn(
                "cargo check --target aarch64-linux-android -p euhedral-net --no-default-features --features http2",
                commands,
            )
            # Only loom `cargo test` commands remain in cargo-checks (never ordinary test suites or CUDA builds).
            for s in steps(doc, "cargo-checks"):
                for _, key in cargo_test_sets(s, False, expand_loops=True) + cargo_test_sets(s, True, expand_loops=True):
                    env_dict = dict(dict(key)["env"])
                    self.assertEqual(env_dict.get("RUSTFLAGS"), "--cfg loom", s.get("name"))
            # No artifact upload in cargo-checks (device tests run directly under Bazel).
            self.assertEqual([s for s in steps(doc, "cargo-checks") if "upload-artifact" in s.get("uses", "")], [])
        gh_install = step(GITHUB, "cargo-checks", "Install the toolchain pinned in mise.toml (github)")["run"]
        self.assertIn("--component rustfmt\n", gh_install)
        self.assertNotIn("--component clippy", gh_install)
        self.assertNotIn("x86_64-pc-windows-gnu", gh_install)
        gh_cache = next(s for s in steps(GITHUB, "cargo-checks") if "rust-cache" in s.get("uses", ""))
        self.assertEqual(gh_cache["with"]["shared-key"], "cargo-checks-linux")
        self.assertIs(gh_cache["with"]["save-if"], False)

    def test_cache_warm_matches_cargo_checks_and_miri(self):
        self.assertEqual(set(CACHE_WARM["jobs"]), {"cargo-checks", "miri"})
        cc = CACHE_WARM["jobs"]["cargo-checks"]
        self.assertEqual(cc["runs-on"], "ubuntu-latest")
        self.assertNotIn("strategy", cc)
        cache_step = next(s for s in cc["steps"] if "rust-cache" in s.get("uses", ""))
        self.assertEqual(cache_step["with"]["shared-key"], "cargo-checks-linux")
        warm_text = json.dumps(cc)
        self.assertNotIn("windows-2025", warm_text)
        self.assertNotIn("cargo clippy", warm_text)
        self.assertIn("aarch64-linux-android", warm_text)
        self.assertIn("cargo doc --no-deps --workspace", warm_text)
        self.assertIn("cargo doc --no-deps -p euhedral-memory -p euhedral-gpu --features cuda,vulkan", warm_text)
        self.assertIn("cargo doc --no-deps -p euhedral-media --features nvidia,fake", warm_text)
        self.assertIn("--cfg loom", warm_text)

    def test_the_device_job_runs_bazel_gpu_tests_on_a_shared_grant_of_the_card(self):
        self.assertNotIn("device", GITEA["jobs"])
        device = GITEA["jobs"]["device-bazel"]
        self.assertEqual(device["runs-on"], "arbiter-gpu-bazel")
        self.assertEqual(device["needs"], ["changes"])
        self.assertEqual(device["env"]["ARBITER_ARGS"], "--threads 8 --mem 8G --gpu shared:4")
        self.assertEqual(device["env"]["ARBITER_EST"], "600")
        self.assertEqual(device["env"]["EUHEDRAL_NVRTC_DIR"], "${{ vars.EUHEDRAL_NVRTC_DIR }}")
        self.assertEqual(device["env"]["MEMORY"], "${{ needs.changes.outputs.euhedral_memory }}")
        self.assertEqual(device["env"]["GPU"], "${{ needs.changes.outputs.euhedral_gpu }}")
        self.assertEqual(device["env"]["MEDIA"], "${{ needs.changes.outputs.euhedral_media }}")
        self.assertNotIn("device", GITHUB["jobs"])
        self.assertNotIn("device-bazel", GITHUB["jobs"])
        # Runs on arbiter-gpu-bazel with no token, no secret, no actions, and no Cargo/mise/rustup.
        self.assertEqual([s for s in device["steps"] if "uses" in s], [])
        text = json.dumps(device)
        self.assertIsNone(SECRETS.search(text))
        self.assertIsNone(FORGE_TOKEN.search(text))
        for token in ("GITEA_TOKEN", "GITHUB_TOKEN", "--local_resources"):
            self.assertNotIn(token, text)
        for command in runs(GITEA, "device-bazel"):
            self.assertNotRegex(command, r"\bcargo\b|\bmise\b|\brustup\b")
        self.assertEqual(
            [s.get("name") for s in device["steps"]],
            [
                "Copy the runner's checkout (gitea)",
                "NVRTC (gitea)",
                "Device tests (gitea)",
                "Stop the Bazel server (gitea)",
            ],
        )
        self.assertEqual(device["steps"][0]["run"], "cp -a /checkout/. .")
        nvrtc = device["steps"][1]["run"]
        self.assertIn('test -n "$EUHEDRAL_NVRTC_DIR" ||', nvrtc)
        self.assertIn('echo "EUHEDRAL_NVRTC=$EUHEDRAL_NVRTC_DIR/libnvrtc.so.13" >> "$GITHUB_ENV"', nvrtc)
        self.assertIn('echo "LD_LIBRARY_PATH=$EUHEDRAL_NVRTC_DIR${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" >> "$GITHUB_ENV"', nvrtc)
        dev_run = device["steps"][2]["run"]
        self.assertIn('if [ "$MEMORY" = true ]; then targets+=(//euhedral-memory/...); fi', dev_run)
        self.assertIn('if [ "$GPU" = true ]; then targets+=(//euhedral-gpu/...); fi', dev_run)
        self.assertIn('if [ "$MEDIA" = true ]; then targets+=(//euhedral-media/...); fi', dev_run)
        self.assertIn('test "${#targets[@]}" -gt 0 ||', dev_run)
        self.assertIn('bazel test "${targets[@]}" --config=ci --config=gpu --local_test_jobs=1', dev_run)
        self.assertEqual(device["steps"][3], {"name": "Stop the Bazel server (gitea)", "if": "always()", "run": "bazel shutdown"})
        # `.bazelrc` enforces that skips fail closed under `--config=gpu`.
        with open(os.path.join(ROOT, ".bazelrc")) as f:
            bazelrc = f.read()
        self.assertIn("test:gpu --test_tag_filters=gpu", bazelrc)
        self.assertIn("test:gpu --test_env=EUHEDRAL_DEVICE_REQUIRED=1", bazelrc)
        self.assertIn("test:gpu --test_env=EUHEDRAL_VULKAN_REQUIRED=1", bazelrc)
        self.assertIn("test:gpu --test_env=EUHEDRAL_NVDEC_REQUIRED=1", bazelrc)
        self.assertIn("test:gpu --test_env=EUHEDRAL_NVENC_REQUIRED=1", bazelrc)
        self.assertIn("test:gpu --test_env=VK_ICD_FILENAMES", bazelrc)
        self.assertIn("test:gpu --test_env=VK_DRIVER_FILES", bazelrc)
        self.assertIn("test:gpu --test_arg=--test-threads=1", bazelrc)

    def test_no_device_crate_no_device_job(self):
        condition = GITEA["jobs"]["device-bazel"]["if"]
        self.assertEqual(sorted(CHANGES_OUTPUT.findall(condition)), ["euhedral_gpu", "euhedral_media", "euhedral_memory"])
        self.assertNotIn("&&", condition)

    def test_every_docker_job_asks_for_what_it_uses(self):
        for job, body in local_jobs(GITEA).items():
            if body["runs-on"] == WINDOWS_LABEL:
                continue  # a VM: the runner holds it to its own 30 minutes, and the job asks the arbiter for nothing
            if body["runs-on"] not in DOCKER_LABELS:
                self.fail(f"{job} runs on {body['runs-on']}, not one of the project's labels")
            if body.get("env", {}).get("ARBITER") == "off":
                continue
            env = body["env"]
            self.assertRegex(env["ARBITER_ARGS"], r"^--threads \d+ --mem \d+[MG]( --gpu shared:\d+)?$", job)
            self.assertLessEqual(int(env["ARBITER_EST"]), 600, job)

    def test_the_labels_that_carry_the_seccomp_and_the_card(self):
        # Miri runs on the unconfined label; Bazel builds and io_uring tests run on `arbiter-docker-bazel`; GPU tests
        # run on `arbiter-gpu-bazel`.
        expected = {
            "changes": "arbiter-docker", "workflows": "arbiter-docker", "ci-ok": "arbiter-docker",
            "cargo-checks": "arbiter-docker",
            "miri-build": "arbiter-docker-unconfined", "miri": "arbiter-docker-unconfined",
            "verus": "arbiter-docker-bazel", "device-bazel": "arbiter-gpu-bazel",
            "check-repo": "arbiter-docker", "bazel": "arbiter-docker-bazel",
            "bazel-release": "arbiter-docker-bazel",
            "windows-bazel": WINDOWS_LABEL,
        }
        self.assertEqual({j: b["runs-on"] for j, b in local_jobs(GITEA).items()}, expected)

    def test_the_shard_lease_covers_the_largest_shard(self):
        # The lease is the job's, set before the matrix expands, so it cannot follow a shard: it is the largest one's.
        with open(os.path.join(HERE, "miri-shards.json")) as f:
            shards = json.load(f)

        def gigabytes(size):
            return int(size[:-1]) / (1024 if size[-1] == "M" else 1)

        most = max((s.get("mem", affected.MIRI_MEM) for s in shards), key=gigabytes)
        args = GITEA["jobs"]["miri"]["env"]["ARBITER_ARGS"]
        self.assertEqual(args, f"--threads {affected.SEEDS_PER_JOB} --mem {most}")
        self.assertNotIn("matrix.", args)
        self.assertNotIn("matrix.", GITEA["jobs"]["miri"]["env"]["ARBITER_EST"])

    def test_a_docker_job_has_no_timeout_of_its_own(self):
        # The runner holds a docker job to its lease; the proxy job, which waits outside it, is the called workflow's.
        for job, body in local_jobs(GITEA).items():
            self.assertNotIn("timeout-minutes", body, job)

    def test_no_job_calls_a_workflow(self):
        self.assertEqual([j for j, b in GITEA["jobs"].items() if "uses" in b], [])
        for job, body in local_jobs(GITEA).items():
            self.assertIn("steps", body, job)
            self.assertIn("runs-on", body, job)

    def test_a_failed_proof_fails_the_run(self):
        for doc in (GITEA, GITHUB):
            self.assertEqual(doc["jobs"]["verus"]["if"], "needs.changes.outputs.proofs == 'true'")
            self.assertIn("steps.affected.outputs.euhedral_core", doc["jobs"]["changes"]["outputs"]["proofs"])
            self.assertEqual(doc["jobs"]["verus"]["strategy"], {"matrix": {"root": ["weak", "structures", "core"]}})
            commands = [step.get("run") for step in steps(doc, "verus")]
            self.assertIn('/usr/bin/python3 -I scripts/verus/measure_step.py release /usr/bin/bash scripts/verus/release.sh "$PROOF_ROOT"',
                          commands)
            self.assertIn(
                '/usr/bin/python3 -I scripts/verus/measure_step.py post-verify '
                '/usr/bin/python3 -I scripts/verus/post_checks.py "$RUNNER_TEMP/verus-out/vir" "$PROOF_ROOT"', commands)
            self.assertIn("verus", doc["jobs"]["ci-ok"]["needs"])
            for check in ("release.sh", "post_checks.py"):
                step, = [step for step in steps(doc, "verus") if check in step.get("run", "")]
                self.assertNotIn("if", step)
                self.assertEqual(step["env"], {"PROOF_ROOT": "${{ matrix.root }}"})
            objective, = [s for s in steps(doc, "verus") if "objective_audit.py" in s.get("run", "")]
            self.assertEqual(objective["if"], "matrix.root == 'weak'")
        self.assertEqual(steps(GITEA, "verus")[0]["run"], "cp -a /checkout/. .")
        self.assertFalse(any("uses" in step for step in steps(GITEA, "verus")))

    def test_only_release_inputs_and_mounted_proof_clients_invalidate_structure_proofs(self):
        pack = os.path.join(ROOT, "scripts/verus/pack_inputs.sh")
        with tempfile.TemporaryDirectory() as directory:
            tree = pathlib.Path(directory)
            output = tree / "archives"
            for folder in ("vendor", ".cargo", "verus"):
                (output / folder).mkdir(parents=True)
            files = (
                "Cargo.toml", "Cargo.lock", "mise.toml", "scripts/ci/verus-version",
                "scripts/verus/route_vir.py", "scripts/verus/check_verified.py",
                "euhedral-gpu/examples/demo.rs", "euhedral-memory/examples/demo.rs",
                "euhedral-weak-memory/src/lib.rs", "euhedral-data-structures/tests/unit/queues/core/pending.rs",
                "euhedral-hashing/tests/verus_trust/ingest.rs", "euhedral-hashing/src/lib.rs",
                "euhedral-hashing/build.rs", "euhedral-hashing/BUILD.bazel", "euhedral-hashing/verus-files.toml",
                "euhedral-core/src/ingest/queue.rs", "euhedral-ingest-proofs/src/lib.rs",
                "euhedral-hardware-utils/src/lib.rs", "euhedral-hashing/Cargo.toml",
            )
            for name in files:
                path = tree / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(name)

            def inputs():
                subprocess.run(["/usr/bin/bash", pack, output], cwd=tree, check=True)
                return {path.stem: path.read_bytes() for path in output.glob("*.tar")}

            before = inputs()
            self.assertEqual(set(before), {"workspace", "weak", "structures", "core", "vendor", "verus"})
            for name, changed in (
                ("euhedral-hashing/tests/verus_trust/ingest.rs", set()),
                ("euhedral-hashing/BUILD.bazel", set()),
                ("euhedral-hashing/verus-files.toml", set()),
                ("euhedral-core/src/ingest/queue.rs", {"core"}),
                ("euhedral-hashing/src/lib.rs", {"structures"}),
                ("euhedral-data-structures/tests/unit/queues/core/pending.rs", {"structures"}),
                ("euhedral-hashing/build.rs", {"structures"}),
            ):
                with self.subTest(name=name):
                    (tree / name).write_text("changed")
                    after = inputs()
                    (tree / name).write_text(name)
                    self.assertEqual({key for key in before if before[key] != after[key]}, changed)

    def test_measured_release_requires_a_successful_verifier_and_proof_counts(self):
        scripts = os.path.join(ROOT, "scripts", "verus")
        for layer, package in (("weak", "euhedral-weak-memory"), ("structures", "euhedral-data-structures"),
                               ("core", "euhedral-ingest-proofs")):
            expected_crates = ["vstd", package] if layer == "weak" else [package]
            proof_counts = "".join(
                f"Checking {crate} v0.1.0\nverification results:: 1 verified, 0 errors\n" for crate in expected_crates
            )
            cases = (
                ("no counts", "", 0, False, 1),
                ("verifier fails", proof_counts, 42, False, 42),
                ("tee fails", proof_counts, 0, True, 73),
                ("missing VIR", proof_counts, 0, False, 1),
                ("verified", proof_counts, 0, False, 0),
            )
            for name, output, verifier_status, fail_tee, expected in cases:
                with self.subTest(name=name, layer=layer), tempfile.TemporaryDirectory() as directory:
                    bin_dir = os.path.join(directory, "bin")
                    os.mkdir(bin_dir)
                    mode = "verify" if layer == "weak" else "focus"
                    flags = "" if layer == "weak" else " --features verus"
                    invocation = f"verus {mode} --locked --release -p {package}{flags} -- --log vir"
                    write_log = "" if name == "missing VIR" else 'echo vir >"$log/crate.vir"'
                    commands = {
                        "cargo": "exit 0",
                        "cargo-verus": (
                            'if [ "${CARGO_PROFILE_RELEASE_BUILD_OVERRIDE_OPT_LEVEL:-}" != 1 ]; then\n'
                            "  echo missing-release-build-override >&2\n"
                            "  exit 74\n"
                            "fi\n"
                            f'[[ "$*" == "{invocation}" && "$VIR_PACKAGE" == "{package}" ]] || exit 75\n'
                            'log="$VIR_OUTPUT/${VIR_PACKAGE//-/_}"\nmkdir -p "$log"\n'
                            f"{write_log}\n"
                            f"cat >/dev/null\nprintf %s {shlex.quote(output)}\nexit {verifier_status}"
                        ),
                    }
                    if fail_tee:
                        commands["tee"] = "cat >/dev/null\nexit 73"
                    for command, script in commands.items():
                        executable = os.path.join(bin_dir, command)
                        with open(executable, "w") as f:
                            f.write(f"#!/usr/bin/bash\n{script}\n")
                        os.chmod(executable, 0o700)
                    for archive in ("workspace", "weak", "structures", "core", "vendor", "verus"):
                        files = (["scripts/verus/check_verified.py", "euhedral-core/Cargo.toml"]
                                 if archive == "workspace" else ["--files-from=/dev/null"])
                        subprocess.run(["tar", "-cf", os.path.join(directory, archive + ".tar"), *files],
                                       cwd=ROOT, check=True)
                    result = subprocess.run(
                        ["/usr/bin/python3", "-I", os.path.join(scripts, "measure_step.py"), "release",
                         "/usr/bin/bash", os.path.join(scripts, "verify.sh"), layer, "result.zst"],
                        cwd=directory,
                        env={"PATH": bin_dir + os.pathsep + os.defpath},
                        capture_output=True,
                        text=True,
                    )
                    self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
                    self.assertIn(f"status={expected}", result.stderr)
                    if name == "no counts":
                        self.assertIn("check_verified: 0 verification results lines", result.stderr)
                    if name == "verified":
                        for crate in expected_crates:
                            self.assertIn(f"{crate} (1, 0)", result.stdout)

    def test_verus_dependent_jobs_propagate_their_audit_without_repeating_probes(self):
        with tempfile.TemporaryDirectory() as directory:
            for name in ("measure_step.py", "post_checks.py"):
                shutil.copy(os.path.join(ROOT, "scripts", "verus", name), directory)
            with open(os.path.join(directory, "vir_trust.py"), "w") as audit:
                audit.write("import sys\nassert sys.argv[1] == 'vir'\n"
                            "sys.exit({'structures': 42, 'core': 73}[sys.argv[2]])\n")
            for root, status in (("structures", 42), ("core", 73)):
                result = subprocess.run(["/usr/bin/python3", "-I", "post_checks.py", "vir", root],
                                        cwd=directory, capture_output=True, text=True)
                self.assertEqual(result.returncode, status, result.stderr)
                self.assertIn("verus-metrics step=vir-trust", result.stderr)
                self.assertNotIn("verus-metrics step=probes", result.stdout + result.stderr)

    def test_verus_post_checks_overlap_and_report_in_order(self):
        for doc in (GITEA, GITHUB):
            command, = [s["run"] for s in steps(doc, "verus") if "scripts/verus/post_checks.py" in s.get("run", "")]
            for audit_status, probe_status in ((0, 0), (42, 0), (0, 73), (42, 73)):
                with self.subTest(audit=audit_status, probes=probe_status), tempfile.TemporaryDirectory() as directory:
                    scripts = os.path.join(directory, "scripts", "verus")
                    os.makedirs(scripts)
                    for name in ("measure_step.py", "post_checks.py"):
                        shutil.copy(os.path.join(ROOT, "scripts", "verus", name), scripts)
                    gate = os.path.join(directory, "probe_started")
                    done = os.path.join(directory, "probe_done")
                    os.mkfifo(gate)
                    with open(os.path.join(scripts, "vir_trust.py"), "w") as f:
                        f.write(
                            "import sys\n"
                            f"assert sys.argv[1:] == [{os.path.join(directory, 'verus-out', 'vir')!r}, 'weak']\n"
                            f"with open({gate!r}) as channel:\n"
                            "    assert channel.read() == 'started'\n"
                            "print('audit completed')\n"
                            f"sys.exit({audit_status})\n"
                        )
                    with open(os.path.join(scripts, "probes.py"), "w") as f:
                        f.write(
                            "import os, pathlib, sys\n"
                            f"with open({gate!r}, 'w') as channel:\n"
                            "    channel.write('started')\n"
                            "jobs = str(max(1, min(7, len(os.sched_getaffinity(0)) - 1)))\n"
                            "assert sys.argv[1:] == ['--jobs', jobs], sys.argv[1:]\n"
                            "assert os.environ['CARGO_BUILD_JOBS'] == jobs\n"
                            f"pathlib.Path({done!r}).touch()\n"
                            "print('probes completed')\n"
                            f"sys.exit({probe_status})\n"
                        )
                    with subprocess.Popen(
                        ["/usr/bin/bash", "-eo", "pipefail", "-c", command],
                        cwd=directory,
                        env=os.environ | {"RUNNER_TEMP": directory, "PROOF_ROOT": "weak"},
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                        start_new_session=True,
                    ) as job:
                        try:
                            stdout, stderr = job.communicate(timeout=10)
                        except subprocess.TimeoutExpired:
                            os.killpg(job.pid, signal.SIGKILL)
                            job.wait()
                            self.fail("the probes never signaled that they started concurrently with the audit")
                    expected = ["audit completed"] if audit_status else ["audit completed", "probes completed"]
                    self.assertEqual(job.returncode, audit_status or probe_status, stdout + stderr)
                    self.assertTrue(os.path.exists(done), stdout + stderr)
                    self.assertEqual([line for line in stdout.splitlines() if not line.startswith("verus-metrics ")], expected)
                    self.assertIn("verus-metrics step=vir-trust", stderr)
                    self.assertIn("verus-metrics step=post-verify", stderr)
                    self.assertEqual("verus-metrics step=probes" in stdout, not audit_status)

    def test_every_verus_run_checks_the_release_build(self):
        # The verification and probe suites build the release code that ships.
        with open(os.path.join(ROOT, "scripts", "verus", "verify.sh")) as script:
            verify = script.read()
        self.assertIn('--locked --release -p "$package" "${features[@]}" -- --log vir', verify)
        self.assertIn("scripts/verus/route_vir.py", verify)
        sys.path.insert(0, os.path.join(ROOT, "scripts", "verus"))
        import probes

        expected_suites = {"euhedral-weak-memory/probes"}
        self.assertEqual(len(probes.SUITES), len(expected_suites))
        self.assertEqual({suite.relative_to(probes.ROOT).as_posix() for suite, _ in probes.SUITES}, expected_suites)
        for suite, args in probes.SUITES:
            self.assertEqual(args, ["focus", "--locked", "--release", "--features", "verus", "--", "--no-cheating"])
            self.assertEqual(probes.verus_tables((suite / "Cargo.toml").read_text()), {"package": {"verify": True}})

    def test_the_windows_bazel_job_is_needed_by_ci_ok(self):
        self.assertNotIn("windows-workspace", GITEA["jobs"])
        self.assertIn("windows-bazel", GITEA["jobs"]["ci-ok"]["needs"])

    def test_github_runs_bazel_only_on_windows(self):
        # No Cargo job runs on Windows; `bazel-windows` covers Windows Clippy, tests, and the IoRing report.
        for name, body in GITHUB["jobs"].items():
            if name != "bazel-windows":
                self.assertNotIn("windows-2025", json.dumps(body), name)
        job = GITHUB["jobs"]["bazel-windows"]
        self.assertEqual(job["runs-on"], "windows-2025")
        self.assertEqual(job["needs"], "changes")
        self.assertEqual(job["if"], ANY_OR_LINT)
        self.assertEqual(job["defaults"], {"run": {"shell": "bash"}})
        # The output base is short so that link.exe can open the doc tests' inputs (it takes no path of 260 characters); the
        # other path flags are the repository's .bazelrc (test_the_windows_path_flags_are_in_bazelrc).
        self.assertEqual(steps(GITHUB, "bazel-windows")[1:], [
            step(GITHUB, "bazel", "Bazel is the version in .bazelversion (github)"),
            {"name": "Short output base (github)", "run": SHORT_OUTPUT_BASE},
            {
                "name": "Bazel clippy on the Windows platform",
                "env": {
                    "MSYS_NO_PATHCONV": "1",
                    "CRATES": "${{ needs.changes.outputs.crates }}",
                    "LINT_CRATES": "${{ needs.changes.outputs.lint_crates }}",
                },
                "run": BAZEL_WINDOWS_CLIPPY_RUN,
            },
            {
                "name": "Bazel test on the Windows platform",
                "if": "needs.changes.outputs.any == 'true'",
                "env": {"MSYS_NO_PATHCONV": "1"},
                "run": BAZEL_WINDOWS,
            },
            {
                "name": "Which ring did the runner offer (euhedral-io on Windows)",
                "if": "needs.changes.outputs.any == 'true' && needs.changes.outputs.euhedral_io == 'true'",
                "env": {"MSYS_NO_PATHCONV": "1"},
                "run": BAZEL_WINDOWS_RING,
            },
            {
                "name": "CUDA unit tests (euhedral-memory)",
                "if": "needs.changes.outputs.any == 'true' && needs.changes.outputs.euhedral_memory == 'true'",
                "env": {"MSYS_NO_PATHCONV": "1"},
                "run": BAZEL_WINDOWS_MEMORY_CUDA_UNIT,
            },
            {
                "name": "CUDA unit tests (euhedral-gpu)",
                "if": "needs.changes.outputs.any == 'true' && needs.changes.outputs.euhedral_gpu == 'true'",
                "env": {"MSYS_NO_PATHCONV": "1"},
                "run": BAZEL_WINDOWS_GPU_CUDA_UNIT,
            },
            {
                "name": "CUDA unit tests (euhedral-media)",
                "if": "needs.changes.outputs.any == 'true' && needs.changes.outputs.euhedral_media == 'true'",
                "env": {"MSYS_NO_PATHCONV": "1"},
                "run": BAZEL_WINDOWS_MEDIA_CUDA_UNIT,
            },
            {"name": "Stop the Bazel server", "if": "always()", "run": "bazel shutdown"},
        ])
        self.assertEqual(steps(GITHUB, "bazel-windows")[0], CHECKOUT)
        self.assertIn("bazel-windows", GITHUB["jobs"]["ci-ok"]["needs"])

    def test_the_windows_bazel_job_runs_the_github_jobs_steps(self):
        # The same checkout and commands as GitHub's `bazel-windows`: only the `(github)` steps change their suffix.
        def renamed(s):
            return {**s, "name": s["name"].replace("(github)", "(gitea)")} if "name" in s else s

        self.assertEqual(steps(GITEA, "windows-bazel"), [renamed(s) for s in steps(GITHUB, "bazel-windows")])
        self.assertNotIn("env", GITEA["jobs"]["windows-bazel"])

    def test_the_windows_path_flags_are_in_bazelrc(self):
        # The Windows job's only machine-layer line is the output base; the rest of the path budget is the repository's.
        with open(os.path.join(ROOT, ".bazelrc")) as f:
            lines = [re.sub(r"#.*", "", l).strip() for l in f]
        last = {}
        for line in lines:
            m = re.match(r"common:windows\s+(--[\w]+)(?:=(\S*))?$", line)
            if m:
                last[m.group(1)] = line
        for flag, line in {
            "--platforms": "common:windows --platforms=@euhedral_build//platforms:windows_x86_64",
            "--experimental_platform_in_output_dir": "common:windows --experimental_platform_in_output_dir",
            "--experimental_override_platform_cpu_name":
                "common:windows --experimental_override_platform_cpu_name=@euhedral_build//platforms:windows_x86_64=w",
            "--compilation_mode": "common:windows --compilation_mode=dbg",
        }.items():
            # The last line decides: a later line for the same flag would override it.
            self.assertEqual(last.get(flag), line)

    def test_no_host_or_port_is_written_in_either_workflow(self):
        for path in (".gitea/workflows/ci.yml", ".github/workflows/ci.yml"):
            with open(os.path.join(ROOT, path)) as f:
                text = f.read()
            self.assertNotIn("localhost", text, path)
            # No URL at all: a host, with or without a port, is the forge's to say (an allowed one is listed here).
            allowed = []
            self.assertEqual([u for u in re.findall(r"[\w+.-]*://\S*", text) if u not in allowed], [], path)
            self.assertNotRegex(text, r":(8929|18929|2224|12224|3002|13002)\b", path)

    def test_the_clone_directory_is_no_tracked_path(self):
        out = subprocess.run(["git", "ls-files", ".ci"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
        self.assertEqual(out.strip(), "")
        # affected.py reads the diff of tracked files only, so an untracked clone is never a changed file.

    def test_clippy_runs_via_bazel_on_linux_and_windows_and_never_via_cargo(self):
        # Clippy runs through rules_rust's rust_clippy_aspect (`--config=clippy`) natively on both Linux (`bazel`) and
        # Windows (`windows-bazel` / `bazel-windows`), dynamically grouping per-crate `clippy.toml` overrides.
        self.assertNotIn("windows-check", GITEA["jobs"])
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            raw = json.dumps(doc)
            self.assertNotIn("cargo clippy", raw, name)
            self.assertNotIn("x86_64-pc-windows-gnu", raw, name)
        with open(os.path.join(ROOT, ".bazelrc")) as f:
            bazelrc = f.read()
        for line in (
            "build:clippy --aspects=@rules_rust//rust:defs.bzl%rust_clippy_aspect",
            "build:clippy --output_groups=clippy_checks",
            "build:clippy --@rules_rust//rust/settings:clippy_flags=-D,warnings",
        ):
            self.assertIn(line, bazelrc)
        for doc, win_job in ((GITEA, "windows-bazel"), (GITHUB, "bazel-windows")):
            linux_clippy = step(doc, "bazel", "Bazel clippy")
            self.assertEqual(linux_clippy["run"], BAZEL_CLIPPY_RUN)
            win_clippy = step(doc, win_job, "Bazel clippy on the Windows platform")
            self.assertEqual(win_clippy["run"], BAZEL_WINDOWS_CLIPPY_RUN)
            self.assertEqual(win_clippy["env"]["MSYS_NO_PATHCONV"], "1")

    def test_the_changes_job_starts_no_action_and_no_tool_by_a_relative_name(self):
        # An action starts `node` by name, and the default shell is `bash` by name, from a PATH earlier jobs can write.
        job = GITEA["jobs"]["changes"]
        self.assertEqual([s for s in job["steps"] if "uses" in s], [])
        self.assertEqual(job["defaults"]["run"]["shell"], "/usr/bin/bash --noprofile --norc -eo pipefail {0}")
        for s in job["steps"]:
            self.assertNotIn("shell", s)
        checkout = next(s for s in job["steps"] if s.get("name") == CHECKOUT_STEP)["run"]
        # The token is a one-command header: nothing writes it to the clone's configuration.
        self.assertNotIn("git config", checkout)
        self.assertNotIn("--global", checkout)
        self.assertIn("http.followRedirects", checkout)
        self.assertIn("refs/heads/*:refs/remotes/origin/*", checkout)
        # The run tests its own commit by sha: a ref that moved since (a second merge to main) must not fail or change it.
        self.assertIn('/usr/bin/git cat-file -e "$THIS_SHA^{commit}"', checkout)
        self.assertIn('/usr/bin/git checkout -q --detach "$THIS_SHA"', checkout)
        self.assertNotIn("rev-parse refs/remotes/this/run", checkout)
        self.assertNotIn("--detach refs/", checkout)

    def test_rustdoc_runs_for_the_affected_packages_and_for_a_comment_only_change(self):
        for doc in (GITEA, GITHUB):
            rustdoc = step(doc, "cargo-checks", "Rustdoc")
            self.assertEqual(rustdoc["env"], {
                "RUSTDOCFLAGS": "-D warnings",
                "CRATES": "${{ needs.changes.outputs.crates }}",
                "LINT_CRATES": "${{ needs.changes.outputs.lint_crates }}",
            })
            self.assertNotIn("if", rustdoc)
            self.assertNotIn("continue-on-error", rustdoc)
            self.assertIn("for crate in $CRATES $LINT_CRATES; do", rustdoc["run"])
            self.assertIn('test "${#packages[@]}" -gt 0 ||', rustdoc["run"])
            self.assertIn('cargo doc --no-deps "${packages[@]}"', rustdoc["run"])
            self.assertIn('cargo doc --no-deps -p "$crate" --features cuda,vulkan', rustdoc["run"])
            self.assertIn('cargo doc --no-deps -p euhedral-media --features nvidia,fake', rustdoc["run"])

    def test_every_test_step_runs_a_build_the_build_step_made(self):
        # Cargo keeps one build per package set, profile, feature set, RUSTFLAGS and target selection, so a step whose
        # set the build step did not make would compile it again.
        for doc in (GITEA, GITHUB):
            job_steps = steps(doc, "cargo-checks")
            names = [s.get("name") for s in job_steps]
            build_step = "Build the loom tests once"
            built = {
                k for _, k in cargo_test_sets(
                    job_steps[names.index(build_step)], True, expand_loops=True, job_env=doc["jobs"]["cargo-checks"].get("env")
                )
            }
            self.assertTrue(built)
            later = job_steps[names.index(build_step) + 1:]
            ran = [(c, k) for s in later for c, k in cargo_test_sets(s, False, job_env=doc["jobs"]["cargo-checks"].get("env"))]
            self.assertTrue(ran)
            for command, key in ran:
                self.assertIn(key, built, f"cargo-checks: `{command}` would build a set the build step did not")

    def test_a_test_step_with_a_build_variable_the_build_step_lacks_is_a_different_build(self):
        build = {"run": "cargo test -p euhedral-core --no-run"}
        plain = {"run": "cargo test -p euhedral-core"}
        built = {k for _, k in cargo_test_sets(build, True)}
        self.assertEqual({k for _, k in cargo_test_sets(plain, False)}, built)
        for name in ("RUSTFLAGS", "CARGO_PROFILE_DEV_DEBUG", "CARGO_BUILD_TARGET", "RUSTC_WRAPPER"):
            self.assertFalse({k for _, k in cargo_test_sets({**plain, "env": {name: "x"}}, False)} <= built, name)
            self.assertFalse({k for _, k in cargo_test_sets(plain, False, job_env={name: "x"})} <= built, name)
            self.assertFalse({k for _, k in cargo_test_sets({"run": f"{name}=x cargo test -p euhedral-core"}, False)} <= built, name)
        self.assertEqual({k for _, k in cargo_test_sets({**plain, "env": {"RUST_BACKTRACE": "1"}}, False)}, built)

    def test_the_changes_job_runs_every_repository_script_with_the_isolated_system_python(self):
        for doc in (GITEA, GITHUB):
            seen = 0
            for command in runs(doc, "changes"):
                for line in command.splitlines():
                    for found in re.finditer(r"(\S*python3\S*)(.*?)scripts/ci/", line):
                        seen += 1
                        self.assertEqual(found[1], "/usr/bin/python3", line)
                        self.assertTrue(found[2].startswith(" -I "), line)
            self.assertGreaterEqual(seen, 8)

    def test_the_changes_job_names_no_tool_by_a_bare_name(self):
        # `changes` decides what runs, and the PATH of the Gitea image leads through /cache, which earlier jobs can write:
        # every run step there sets the system PATH and calls python3 by its system path; nothing in it calls git, cargo,
        # mise or rustup by name (affected.py reads the Cargo.toml files and runs /usr/bin/git).
        bare = re.compile(r"(?<![\w/.$-])(python3?|git|cargo|mise|rustc|rustup)(?![\w.-])")
        for doc in (GITEA, GITHUB):
            for step in doc["jobs"]["changes"]["steps"]:
                if "run" not in step:
                    continue
                code = "\n".join(line for line in step["run"].splitlines() if not line.lstrip().startswith("#"))
                self.assertIsNone(bare.search(code), f"{step['name']}: {bare.search(code)}")
        for step in GITEA["jobs"]["changes"]["steps"]:
            if "run" in step:
                self.assertEqual(step.get("env", {}).get("PATH"), "/usr/bin:/bin", step["name"])
        self.assertEqual([s["name"] for s in GITEA["jobs"]["changes"]["steps"] if MISE_TOOLCHAIN_STEP == s.get("name")], [])

    def test_the_scripts_the_changes_job_runs_start_no_tool_by_a_bare_name(self):
        for script in ("affected.py", "merge_push.py"):
            with open(os.path.join(HERE, script)) as f:
                tree = ast.parse(f.read())
            STARTERS = {"subprocess." + f for f in ("run", "Popen", "call", "check_call", "check_output")}
            calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call) and ast.unparse(n.func) in STARTERS]
            self.assertTrue(calls, script)
            constants = {t.id: n.value.value for n in tree.body if isinstance(n, ast.Assign) and isinstance(n.value, ast.Constant)
                         for t in n.targets if isinstance(t, ast.Name)}
            for call in calls:
                command = call.args[0]
                first = command.elts[0] if isinstance(command, ast.List) else command
                # A tool is a path: a literal, or a module-level constant whose value is one.
                if isinstance(first, ast.Name):
                    self.assertIn(first.id, constants, f"{script}:{call.lineno}")
                    path = constants[first.id]
                else:
                    self.assertIsInstance(first, ast.Constant, f"{script}:{call.lineno}")
                    path = first.value
                self.assertTrue(path.startswith("/usr/bin/"), f"{script}:{call.lineno}: {path}")
            self.assertEqual(constants.get("GIT"), "/usr/bin/git", script)

    def test_every_python3_in_the_workflows_is_the_isolated_system_python(self):
        runs_of = []
        for path in sorted(glob.glob(os.path.join(ROOT, ".gitea/workflows/*.y*ml")) + glob.glob(os.path.join(ROOT, ".github/workflows/*.y*ml"))):
            doc = load(os.path.relpath(path, ROOT))
            runs_of += [(path, s["run"]) for job in doc["jobs"].values() for s in job.get("steps", []) if "run" in s]
        seen = 0
        for path, run in runs_of:
            for line in run.splitlines():
                if line.lstrip().startswith("#"):
                    continue
                for found in re.finditer(r"(\S*)python3(\S*)\s*(\S*)", line):
                    seen += 1
                    self.assertEqual(found.groups(), ("/usr/bin/", "", "-I"), f"{path}: {line}")
        self.assertGreaterEqual(seen, 20)

    def test_no_checkout_leaves_the_token_in_the_clone(self):
        paths = sorted(glob.glob(os.path.join(ROOT, ".gitea/workflows/*.y*ml")) + glob.glob(os.path.join(ROOT, ".github/workflows/*.y*ml")))
        self.assertGreaterEqual(len(paths), 3)
        for path in paths:
            for name, job in load(os.path.relpath(path, ROOT))["jobs"].items():
                for step in job.get("steps", []):
                    if step.get("uses", "").startswith("actions/checkout@"):
                        self.assertIs(step.get("with", {}).get("persist-credentials"), False, f"{path} {name}")

    def test_no_job_reads_a_secret(self):
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            self.assertIsNone(SECRETS.search(json.dumps({k: v for k, v in doc.items() if k != "jobs"})), name)
            for job, body in doc["jobs"].items():
                self.assertIsNone(SECRETS.search(json.dumps(body)), f"{name}: {job}")

    def test_every_action_is_one_the_forge_can_run(self):
        allowed = {
            "actions/checkout@v4", "actions/upload-artifact@v3", "actions/download-artifact@v3",
        }
        used = {s["uses"] for body in local_jobs(GITEA).values() for s in body["steps"] if "uses" in s}
        self.assertLessEqual(used, allowed)

    def test_the_toolchain_steps_export_mise_to_the_later_steps(self):
        for job in ("cargo-checks", "miri-build", "miri", "verus"):
            step = next(s for s in steps(GITEA, job) if s.get("name") == "Install the toolchain pinned in mise.toml (gitea)")
            for needle in ("mise install rust", "GITHUB_ENV", "GITHUB_PATH", "RUSTUP_TOOLCHAIN", "CARGO_HOME"):
                self.assertIn(needle, step["run"], job)


# forge's C7 (build/scripts/check-repo.sh), copied: the bazel label has no token to fetch the script, so the `bazel` job runs
# this query itself and the `check-repo` job runs the rest with --skip-c7, after checking that forge's script still builds
# this query.
FORGE_C7 = 'attr(tags, "(\\[|, )gpu(,|\\])", //...) except attr(tags, "(\\[|, )external(,|\\])", //...)'
FORGE_C7_NEW = (
    'attr(tags, "(\\[|, )gpu(,|\\])", //...) except attr(tags, "(\\[|, )external(,|\\])", //...) '
    'except attr(tags, "(\\[|, )gpu-cached(,|\\])", //...)'
)
FORGE_CHECK = '"$RUNNER_TEMP/forge/build/scripts/check-repo.sh"'
SYSTEM_PATH = {"PATH": "/usr/bin:/bin"}  # the image's own tools: /cache, first on its PATH, is writable by earlier jobs
CHECK_REPO_CHECKOUT_ENV = {
    "FORGE_URL": "${{ github.server_url }}",
    "FORGE_TOKEN": "${{ github.token }}",
    "THIS_REPO": "${{ github.repository }}",
    "THIS_REF": "${{ github.ref }}",
    "THIS_SHA": "${{ github.sha }}",
} | SYSTEM_PATH
CHECK_REPO_CHECKOUT_RUN = (
    'test -n "$FORGE_URL" || { echo "the server URL is unset"; exit 1; }\n'
    'auth=$(printf \'x-access-token:%s\' "$FORGE_TOKEN" | base64 -w0)\n'
    "git init -q .\n"
    'GIT_CONFIG_COUNT=2 GIT_CONFIG_KEY_0="http.$FORGE_URL/.extraHeader" '
    'GIT_CONFIG_VALUE_0="Authorization: Basic $auth" \\\n'
    "  GIT_CONFIG_KEY_1=http.followRedirects GIT_CONFIG_VALUE_1=false \\\n"
    '  git fetch -q --depth 1 "$FORGE_URL/$THIS_REPO.git" "$THIS_REF"\n'
    'test "$(git rev-parse FETCH_HEAD)" = "$THIS_SHA" || '
    '{ echo "the ref $THIS_REF is no longer at $THIS_SHA"; exit 1; }\n'
    "git checkout -q --detach FETCH_HEAD\n"
)
CHECK_REPO_TOKEN_ENV_KEYS = {
    "Check out the commit (gitea)": "FORGE_TOKEN",
    "Fetch forge's main (gitea)": "FORGE_TOKEN",
    "forge's repo check, C7 aside (gitea)": "FORGE_READ_TOKEN",
}
FORGE_TOKEN = re.compile(r"\b(?:github|gitea)\.token\b", re.IGNORECASE)


def check_repo_safety_violations(job):
    """Return safety-contract violations for the Gitea `check-repo` job (empty when safe)."""
    violations = []
    if job.get("defaults") != {"run": {"shell": ABSOLUTE_SHELL}}:
        violations.append(f"defaults.run.shell must be {ABSOLUTE_SHELL!r}")

    for key, value in job.items():
        if key == "steps":
            continue
        raw = json.dumps(value)
        if FORGE_TOKEN.search(raw) or SECRETS.search(raw):
            violations.append(f"job key {key!r} must not reference github.token, gitea.token, or secrets")

    job_steps = job.get("steps")
    if isinstance(job_steps, list):
        job_steps = [s for s in job_steps if s.get("name") not in CANCEL_STEP]
    if not isinstance(job_steps, list) or not job_steps:
        violations.append("check-repo must define steps")
        return violations

    for idx, s in enumerate(job_steps):
        label = s.get("name") or s.get("uses") or f"step[{idx}]"
        if "uses" in s:
            violations.append(f"{label}: uses: is forbidden in check-repo")
        if "shell" in s:
            violations.append(f"{label}: step-level shell override is forbidden")
        if set(s) != {"name", "env", "run"}:
            violations.append(f"{label}: step keys must be name, env, run (got {sorted(s)})")
        env = s.get("env")
        if not isinstance(env, dict) or env.get("PATH") != "/usr/bin:/bin":
            violations.append(f"{label}: PATH must be /usr/bin:/bin")
        if SECRETS.search(json.dumps(s)):
            violations.append(f"{label}: secrets reference is forbidden")

        allowed_token_key = CHECK_REPO_TOKEN_ENV_KEYS.get(s.get("name"))
        if allowed_token_key is None:
            if (match := FORGE_TOKEN.search(json.dumps(s))):
                violations.append(f"{label}: unexpected {match.group(0)} reference")
        else:
            if (match := FORGE_TOKEN.search(s.get("run", ""))):
                violations.append(f"{label}: {match.group(0)} must not appear in run script")
            if isinstance(env, dict):
                for k, v in env.items():
                    if k != allowed_token_key and (match := FORGE_TOKEN.search(str(v))):
                        violations.append(f"{label}: {match.group(0)} in unexpected env key {k!r}")

    checkout = job_steps[0]
    if checkout.get("name") != "Check out the commit (gitea)":
        violations.append(f"first step must be 'Check out the commit (gitea)', got {checkout.get('name')!r}")
        return violations

    if checkout.get("env") != CHECK_REPO_CHECKOUT_ENV:
        violations.append(f"checkout env mismatch: {checkout.get('env')!r}")

    run = checkout.get("run", "")
    if not re.search(r'test -n "\$FORGE_URL" \|\| \{[^}\n]*\bexit 1;\s*\}', run):
        violations.append("checkout must reject an empty FORGE_URL")
    if run.count("$FORGE_TOKEN") != 1:
        violations.append(f"checkout must reference $FORGE_TOKEN once, found {run.count('$FORGE_TOKEN')}")
    if "git config" in run:
        violations.append("checkout must not invoke git config")
    if "git init -q ." not in run:
        violations.append("checkout must initialize the repository with git init -q .")

    fetch_cmd = re.search(
        r'GIT_CONFIG_COUNT=2\s+'
        r'GIT_CONFIG_KEY_0="http\.\$FORGE_URL/\.extraHeader"\s+'
        r'GIT_CONFIG_VALUE_0="Authorization: Basic \$auth"\s*\\\n\s*'
        r'GIT_CONFIG_KEY_1=http\.followRedirects\s+'
        r'GIT_CONFIG_VALUE_1=false\s*\\\n\s*'
        r'git fetch -q --depth 1 "\$FORGE_URL/\$THIS_REPO\.git" "\$THIS_REF"(?:\n|$)',
        run,
    )
    if not fetch_cmd:
        before = len(violations)
        if "GIT_CONFIG_COUNT=2" not in run:
            violations.append("checkout must pass GIT_CONFIG_COUNT=2")
        if (
            'GIT_CONFIG_KEY_0="http.$FORGE_URL/.extraHeader"' not in run
            or 'GIT_CONFIG_VALUE_0="Authorization: Basic $auth"' not in run
        ):
            violations.append("checkout must scope Authorization header to http.$FORGE_URL/.extraHeader")
        if "GIT_CONFIG_KEY_1=http.followRedirects GIT_CONFIG_VALUE_1=false" not in run:
            violations.append("checkout must set http.followRedirects=false")
        if 'git fetch -q --depth 1 "$FORGE_URL/$THIS_REPO.git" "$THIS_REF"' not in run:
            violations.append("checkout must shallow-fetch $THIS_REF from $FORGE_URL/$THIS_REPO.git")
        if len(violations) == before:
            violations.append("checkout must pass auth header and followRedirects=false on the git fetch command")

    verify_match = re.search(r'test "\$\(git rev-parse FETCH_HEAD\)" = "\$THIS_SHA" \|\| \{[^}\n]*\bexit 1;\s*\}', run)
    detach_needle = "git checkout -q --detach FETCH_HEAD"
    if not verify_match:
        violations.append("checkout must verify FETCH_HEAD equals $THIS_SHA")
    if detach_needle not in run:
        violations.append("checkout must run detached git checkout of FETCH_HEAD")
    if verify_match and detach_needle in run and verify_match.start() > run.index(detach_needle):
        violations.append("checkout must verify FETCH_HEAD equals $THIS_SHA before git checkout")

    return violations
C7_RUN = (
    f"untagged=$(bazel query '{FORGE_C7}')\n"  # its own line, so a failed query fails the step (bash -e)
    'if [ -n "$untagged" ]; then\n'
    "  printf 'tagged gpu but not external:\\n%s\\n' \"$untagged\"\n"
    "  exit 1\n"
    "fi\n"
)
# The shared steps of both files' `bazel` job, exactly: a step-level `if`, an extra key or an edited line is a change.
BAZEL_STEPS = [
    {
        "name": "The crate lock is current",
        "if": "needs.changes.outputs.any == 'true'",
        "run": 'kept=$(mktemp -d)\n'
        'cp cargo-bazel-lock.json MODULE.bazel.lock Cargo.lock "$kept"\n'
        'CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update\n'
        'for lock in cargo-bazel-lock.json MODULE.bazel.lock Cargo.lock; do\n'
        '  cmp "$kept/$lock" "$lock" || { echo "$lock is stale: run CARGO_BAZEL_REPIN=1 bazel mod deps '
        '--lockfile_mode=update and commit it"; exit 1; }\n'
        'done\n',
    },
    {
        "name": "The BUILD files are generated",
        "if": "needs.changes.outputs.any == 'true'",
        "run": "bazel run //:gazelle --config=ci -- -mode=diff",
    },
    {
        "name": "Bazel clippy",
        "env": {
            "CRATES": "${{ needs.changes.outputs.crates }}",
            "LINT_CRATES": "${{ needs.changes.outputs.lint_crates }}",
        },
        "run": BAZEL_CLIPPY_RUN,
    },
    {
        "name": "Workspace lock scanner and Verus trust check",
        "if": "needs.changes.outputs.any != 'true' && needs.changes.outputs.lint_any == 'true'",
        "run": "bazel test //euhedral-core:lock_scanner_test //euhedral-hashing:verus_trust_test --config=ci",
    },
    {
        "name": "Bazel test",
        "if": "needs.changes.outputs.any == 'true'",
        "run": "bazel test //... --config=ci",
    },
    {
        "name": "Every gpu target is also external (C7)",
        "if": "needs.changes.outputs.any == 'true'",
        "run": C7_RUN,
    },
    # Whatever failed: the caches are collected only in an idle server, and a running one holds the lease.
    {"name": "Stop the Bazel server", "if": "always()", "run": "bazel shutdown"},
]
# The shared steps of both files' `bazel-release` job, exactly: the three `--config=release` stress/replay steps and shutdown.
BAZEL_RELEASE_STEPS = [
    {
        "name": "Source-invariant stress tests in release (euhedral-core)",
        "if": "needs.changes.outputs.euhedral_core == 'true'",
        "run": "bazel test //euhedral-core:unit_test --config=ci --config=release "
        "--test_arg=flow_control::vertex --test_arg=generics:: --test_arg=ingest:: "
        "--test_arg=flow_control::hot_source --test_arg=utils::stop_watch --test_arg=flow_control::edge "
        "--test_arg=control_plane::cache --test_arg=flow_control::views\n",
    },
    {
        "name": "Source-invariant stress tests in release (euhedral-graph)",
        "if": "needs.changes.outputs.euhedral_graph == 'true'",
        "run": "bazel test //euhedral-graph:unit_test --config=ci --config=release --test_arg=sequencer",
    },
    {
        "name": "Replay as recorded, release (euhedral-gpu)",
        "if": "needs.changes.outputs.euhedral_gpu == 'true'",
        "run": "bazel test //euhedral-gpu:unit_test --config=ci --config=release "
        "--test_arg=graph_cache::shared::replay_tests::a_hit_replayed_as_recorded",
    },
    {"name": "Stop the Bazel server", "if": "always()", "run": "bazel shutdown"},
]


def step(doc, job, name):
    return next(s for s in steps(doc, job) if s.get("name") == name)


def render_forge_c7(lines):
    """The query that forge's two C7 lines (the tag pattern and the query) build, as bash would."""
    tag_line, query_line = lines
    pattern = re.fullmatch(r"""tag\(\) \{ printf '(.*)' "\$1"; \}""", tag_line).group(1).replace("\\\\", "\\")
    query = re.fullmatch(r'query "(.*)"', query_line).group(1).replace('\\"', '"')
    return re.sub(r"\$\(tag ([\w-]+)\)", lambda m: pattern.replace("%s", m.group(1)), query)


class Bazel(unittest.TestCase):
    def test_both_files_run_exactly_the_bazel_tests_c7_and_the_shutdown(self):
        # The registry copy is mounted only in the container job, so the vendored-module check is Gitea-only.
        gitea = [
            {"name": "Copy the runner's checkout (gitea)", "run": "cp -a /checkout/. ."},
            {
                "name": "The vendored euhedral_build is the published one (gitea)",
                "run": 'test -d /registry/modules/euhedral_build || '
                '{ echo "the registry copy is not mounted at /registry"; exit 1; }\n'
                '/usr/bin/python3 -I scripts/ci/check_vendored_module.py /registry .\n',
            },
        ] + BAZEL_STEPS
        # The live audio tests need the libraries only the Gitea runner attaches, so they run in a Gitea-only step
        # right after the shared `bazel test //...`.
        at = next(i for i, s in enumerate(gitea) if s.get("name") == "Bazel test") + 1
        audio = step(GITEA, "bazel", "Bazel audio decoder tests (gitea)")
        self.assertEqual(
            audio["run"],
            "audio=/ci-dependencies/audio/lib\n"
            "for lib in libfdk-aac.so.2 libopus.so.0; do\n"
            '  test -r "$audio/$lib" || { echo "the audio library $audio/$lib is not attached to this runner"; exit 1; }\n'
            "done\n"
            "EUHEDRAL_AUDIO_LIBS_SHA=\"$(cat \"$audio/libfdk-aac.so.2\" \"$audio/libopus.so.0\" | sha256sum | cut -d' ' -f1)\"\n"
            "export EUHEDRAL_AUDIO_LIBS_SHA\n"
            "bazel test //euhedral-media:audio_decoders_test --config=ci --config=audio\n",
        )
        self.assertNotIn("continue-on-error", audio)
        self.assertEqual(audio["if"], "needs.changes.outputs.any == 'true'")
        with open(os.path.join(ROOT, ".bazelrc")) as f:
            bazelrc = f.read()
        for line in (
            "test:audio --test_env=EUHEDRAL_FDK_AAC=/ci-dependencies/audio/lib/libfdk-aac.so.2",
            "test:audio --test_env=EUHEDRAL_OPUS=/ci-dependencies/audio/lib/libopus.so.0",
            "test:audio --test_env=EUHEDRAL_AUDIO_REQUIRED=1",
            "test:audio --test_env=EUHEDRAL_AUDIO_LIBS_SHA",
        ):
            self.assertIn(line, bazelrc)
        gitea.insert(at, audio)
        github = [
            CHECKOUT,
            {
                "name": "Bazel is the version in .bazelversion (github)",
                "run": 'have=$(bazel --version)\n'
                'test "$have" = "bazel $(cat .bazelversion)" || '
                '{ echo "bazel is \'$have\', .bazelversion says $(cat .bazelversion)"; exit 1; }\n',
            },
        ] + BAZEL_STEPS
        self.assertEqual(steps(GITEA, "bazel"), gitea)
        self.assertEqual(steps(GITHUB, "bazel"), github)
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            self.assertEqual(doc["jobs"]["bazel"]["defaults"], {"run": {"shell": "bash"}}, name)
            self.assertIn("bazel", doc["jobs"]["ci-ok"]["needs"], name)
            self.assertNotIn("--config=release", json.dumps(doc["jobs"]["bazel"]), name)

    def test_both_files_run_exactly_the_bazel_release_steps_and_shutdown(self):
        gitea = [
            {"name": "Copy the runner's checkout (gitea)", "run": "cp -a /checkout/. ."},
        ] + BAZEL_RELEASE_STEPS
        github = [
            CHECKOUT,
            step(GITHUB, "bazel", "Bazel is the version in .bazelversion (github)"),
        ] + BAZEL_RELEASE_STEPS
        self.assertEqual(steps(GITEA, "bazel-release"), gitea)
        self.assertEqual(steps(GITHUB, "bazel-release"), github)
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            job = doc["jobs"]["bazel-release"]
            self.assertEqual(job["needs"], "changes", name)
            self.assertEqual(job["if"], BAZEL_RELEASE_IF, name)
            self.assertEqual(job["defaults"], {"run": {"shell": "bash"}}, name)
            self.assertIn("bazel-release", doc["jobs"]["ci-ok"]["needs"], name)
        self.assertEqual(GITHUB["jobs"]["bazel-release"]["runs-on"], "ubuntu-latest")
        self.assertEqual(GITHUB["jobs"]["bazel-release"]["timeout-minutes"], 60)

    def test_the_gitea_bazel_job_is_on_the_bazel_label_and_reads_no_token(self):
        for job_name in ("bazel", "bazel-release"):
            job = GITEA["jobs"][job_name]
            self.assertEqual(job["runs-on"], "arbiter-docker-bazel", job_name)
            # The runner gives the job no token, so actions/checkout cannot work: the job copies the runner's checkout.
            self.assertEqual([s for s in job["steps"] if "uses" in s], [], job_name)
            text = json.dumps(job)
            self.assertIsNone(SECRETS.search(text), job_name)
            self.assertIsNone(FORGE_TOKEN.search(text), job_name)
            for token in ("GITEA_TOKEN", "GITHUB_TOKEN", "vars."):
                self.assertNotIn(token, text, job_name)
            # The container rc's --local_resources=memory=5734 is 70 % of an 8G lease; no command passes another.
            self.assertEqual(job["env"]["ARBITER_ARGS"], "--threads 8 --mem 8G", job_name)
            self.assertEqual(job["env"]["ARBITER_EST"], "600", job_name)
            self.assertNotIn("--local_resources", text, job_name)

    def test_bazel_release_gating_covers_only_release_stress_crates_and_never_comment_only_changes(self):
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            job = doc["jobs"]["bazel-release"]
            self.assertEqual(job["needs"], "changes", name)
            self.assertEqual(job["if"], BAZEL_RELEASE_IF, name)
            self.assertEqual(
                sorted(CHANGES_OUTPUT.findall(job["if"])),
                ["any", "euhedral_core", "euhedral_gpu", "euhedral_graph"],
                name,
            )
            self.assertNotIn("lint_", job["if"], name)
            release_steps = [s for s in steps(doc, "bazel-release") if "--config=release" in s.get("run", "")]
            self.assertEqual(
                [(s["name"], s["if"]) for s in release_steps],
                [
                    ("Source-invariant stress tests in release (euhedral-core)", "needs.changes.outputs.euhedral_core == 'true'"),
                    ("Source-invariant stress tests in release (euhedral-graph)", "needs.changes.outputs.euhedral_graph == 'true'"),
                    ("Replay as recorded, release (euhedral-gpu)", "needs.changes.outputs.euhedral_gpu == 'true'"),
                ],
                name,
            )
        # Comment-only changes leave `any` false and `lint_any` true, so `bazel-release` stays skipped.
        graph = affected.Graph(
            {"euhedral-core": "euhedral-core", "euhedral-graph": "euhedral-graph", "euhedral-gpu": "euhedral-gpu"},
            {"euhedral-core": {"euhedral-graph", "euhedral-gpu"}, "euhedral-graph": set(), "euhedral-gpu": set()},
        )
        crates, everything, reason, lint = affected.classify(
            graph, ["euhedral-core/src/lib.rs"], comment_only={"euhedral-core/src/lib.rs"}
        )
        lint_out = affected.outputs(graph, crates, everything, reason, lint=lint)
        self.assertEqual(lint_out["any"], "false")
        self.assertEqual(lint_out["lint_any"], "true")
        self.assertEqual(lint_out["euhedral_core"], "false")
        self.assertEqual(lint_out["euhedral_graph"], "false")
        self.assertEqual(lint_out["euhedral_gpu"], "false")

    def test_bazel_in_ci_is_held_to_the_leases_threads(self):
        with open(os.path.join(ROOT, ".bazelrc")) as f:
            lines = [line.split() for line in f if line.strip() and not line.startswith("#")]
        cpu = [flag for line in lines if line[0] in ("build:ci", "test:ci", "common:ci") for flag in line[1:]
               if flag.startswith("--local_resources=cpu=")]
        for job in ("bazel", "bazel-release", "device-bazel"):
            threads = re.fullmatch(
                r"--threads (\d+) --mem \d+G(?: --gpu shared:\d+)?",
                GITEA["jobs"][job]["env"]["ARBITER_ARGS"],
            ).group(1)
            self.assertEqual(cpu, [f"--local_resources=cpu={threads}"], job)

    def test_the_github_bazel_job_runs_whenever_a_crate_is_affected_or_lint_only(self):
        job = GITHUB["jobs"]["bazel"]
        self.assertEqual(job["runs-on"], "ubuntu-latest")
        self.assertEqual(job["if"], ANY_OR_LINT)

    def test_the_repo_check_is_forges_main_and_fails_when_it_cannot_be_fetched(self):
        job = GITEA["jobs"]["check-repo"]
        self.assertEqual(job["runs-on"], "arbiter-docker")
        self.assertEqual(job["env"], {"ARBITER_ARGS": "--threads 1 --mem 1G", "ARBITER_EST": "60"})
        self.assertEqual(job["defaults"], {"run": {"shell": ABSOLUTE_SHELL}})
        self.assertIn("check-repo", GITEA["jobs"]["ci-ok"]["needs"])
        self.assertNotIn("check-repo", GITHUB["jobs"])
        self.assertEqual(check_repo_safety_violations(job), [])
        # No action (`uses:`) runs in check-repo: an action starts `node` by name from PATH (where /cache comes first).
        job = {**job, "steps": steps(GITEA, "check-repo")}
        self.assertEqual([s for s in job["steps"] if "uses" in s], [])
        names = [
            "Check out the commit (gitea)",
            "Fetch forge's main (gitea)",
            "forge's C7 is the query the bazel job runs (gitea)",
            "forge's repo check, C7 aside (gitea)",
        ]
        self.assertEqual([s.get("name") for s in job["steps"]], names)
        checkout, fetch, c7, check = job["steps"]
        for s in (checkout, fetch, c7, check):
            self.assertEqual(set(s), {"name", "env", "run"}, s["name"])  # no `uses`, no `if`, no `continue-on-error`
            self.assertEqual(s["env"]["PATH"], "/usr/bin:/bin", s["name"])
        self.assertEqual(checkout["env"], CHECK_REPO_CHECKOUT_ENV)
        self.assertEqual(checkout["run"], CHECK_REPO_CHECKOUT_RUN)
        self.assertEqual(fetch["env"], {"FORGE_URL": "${{ vars.FORGE_URL }}", "FORGE_TOKEN": "${{ github.token }}"} | SYSTEM_PATH)
        self.assertEqual(c7["env"], SYSTEM_PATH)
        # Only checkout, forge fetch, and the repo check (FORGE_READ_TOKEN for C5 and C13) hold the job token.
        self.assertEqual(check["env"], SYSTEM_PATH | {
            "GITHUB_SERVER_URL": "${{ github.server_url }}", "CHECK_PINS_BASE": "${{ github.server_url }}",
            "CHECK_PINS_MIRROR_TARGETS": "${{ vars.MIRROR_TARGETS }}",
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null", "FORGE_READ_TOKEN": "${{ github.token }}"})
        # The exact script: the output is kept under pipefail and each required pass line fails the step when missing.
        out = '"$RUNNER_TEMP/check-repo.out"'
        self.assertEqual(check["run"], (
            f"bash {FORGE_CHECK} --skip-c7 --pins . | tee {out}\n"
            f"grep -qE '^check-repo: \\.: C5 pins ok \\(' {out} || "
            "{ echo \"forge's check did not report the pin alignment (C5)\"; exit 1; }\n"
            f"grep -qE '^check-repo: \\.: C13 vendored copies ok \\([1-9][0-9]* compared' {out} || "
            "{ echo \"forge's check did not compare a vendored copy (C13)\"; exit 1; }\n"))
        run = fetch["run"]
        self.assertIn('"$FORGE_URL/euhedral/forge.git" refs/heads/main\n', run)  # main by its full ref, nothing else
        self.assertIn('git -C "$RUNNER_TEMP/forge" checkout -q --detach FETCH_HEAD', run)
        self.assertLess(run.index('rm -rf "$RUNNER_TEMP/forge"'), run.index('git init -q "$RUNNER_TEMP/forge"'))
        self.assertIn(f"test -f {FORGE_CHECK} ||", run)
        # The token is a header of this one command, sent to the forge only.
        self.assertIn('GIT_CONFIG_KEY_0="http.$FORGE_URL/.extraHeader"', run)
        self.assertIn("GIT_CONFIG_KEY_1=http.followRedirects GIT_CONFIG_VALUE_1=false", run)
        self.assertNotIn("git config", run)
        self.assertEqual(run.count("$FORGE_TOKEN"), 1)  # only into the header, never echoed

    def test_check_repo_rejects_uses_steps(self):
        base = copy.deepcopy(GITEA["jobs"]["check-repo"])
        self.assertEqual(check_repo_safety_violations(base), [])

        with_action_checkout = copy.deepcopy(base)
        with_action_checkout["steps"][0] = {"uses": "actions/checkout@v4", "with": {"persist-credentials": False}}
        violations = check_repo_safety_violations(with_action_checkout)
        self.assertTrue(any("uses: is forbidden" in v for v in violations), violations)

        with_extra_uses = copy.deepcopy(base)
        with_extra_uses["steps"].append({"name": "Extra action", "uses": "actions/checkout@v4"})
        violations = check_repo_safety_violations(with_extra_uses)
        self.assertTrue(any("uses: is forbidden" in v for v in violations), violations)

    def test_check_repo_rejects_weakened_checkout_and_environment(self):
        base = copy.deepcopy(GITEA["jobs"]["check-repo"])
        self.assertEqual(check_repo_safety_violations(base), [])

        cases = [
            (
                "missing checkout PATH",
                lambda j: j["steps"][0]["env"].pop("PATH"),
                "PATH must be /usr/bin:/bin",
            ),
            (
                "non-system checkout PATH",
                lambda j: j["steps"][0]["env"].__setitem__("PATH", "/cache:/usr/bin:/bin"),
                "PATH must be /usr/bin:/bin",
            ),
            (
                "missing PATH on later step",
                lambda j: j["steps"][2]["env"].pop("PATH"),
                "PATH must be /usr/bin:/bin",
            ),
            (
                "weakened default shell",
                lambda j: j["defaults"]["run"].__setitem__("shell", "bash"),
                "defaults.run.shell",
            ),
            (
                "step-level shell override",
                lambda j: j["steps"][0].__setitem__("shell", "bash"),
                "step-level shell override",
            ),
            (
                "missing empty FORGE_URL guard",
                lambda j: j["steps"][0].__setitem__(
                    "run",
                    j["steps"][0]["run"].replace(
                        'test -n "$FORGE_URL" || { echo "the server URL is unset"; exit 1; }\n', ""
                    ),
                ),
                "empty FORGE_URL",
            ),
            (
                "GIT_CONFIG_COUNT reduced to 1",
                lambda j: j["steps"][0].__setitem__(
                    "run", j["steps"][0]["run"].replace("GIT_CONFIG_COUNT=2", "GIT_CONFIG_COUNT=1")
                ),
                "GIT_CONFIG_COUNT=2",
            ),
            (
                "unscoped extraHeader",
                lambda j: j["steps"][0].__setitem__(
                    "run", j["steps"][0]["run"].replace('http.$FORGE_URL/.extraHeader', "http.extraHeader")
                ),
                "http.$FORGE_URL/.extraHeader",
            ),
            (
                "followRedirects enabled",
                lambda j: j["steps"][0].__setitem__(
                    "run", j["steps"][0]["run"].replace("GIT_CONFIG_VALUE_1=false", "GIT_CONFIG_VALUE_1=true")
                ),
                "http.followRedirects=false",
            ),
            (
                "broken line continuation detaching fetch env",
                lambda j: j["steps"][0].__setitem__(
                    "run", j["steps"][0]["run"].replace("GIT_CONFIG_VALUE_1=false \\\n", "GIT_CONFIG_VALUE_1=false\n")
                ),
                "on the git fetch command",
            ),
            (
                "missing THIS_REF in fetch",
                lambda j: j["steps"][0].__setitem__(
                    "run", j["steps"][0]["run"].replace('"$THIS_REF"', '"$THIS_SHA"')
                ),
                "shallow-fetch $THIS_REF",
            ),
            (
                "missing FETCH_HEAD SHA check",
                lambda j: j["steps"][0].__setitem__(
                    "run",
                    j["steps"][0]["run"].replace(
                        'test "$(git rev-parse FETCH_HEAD)" = "$THIS_SHA" || '
                        '{ echo "the ref $THIS_REF is no longer at $THIS_SHA"; exit 1; }\n',
                        "",
                    ),
                ),
                "verify FETCH_HEAD equals $THIS_SHA",
            ),
            (
                "SHA check after checkout",
                lambda j: j["steps"][0].__setitem__(
                    "run",
                    j["steps"][0]["run"].replace(
                        'test "$(git rev-parse FETCH_HEAD)" = "$THIS_SHA" || '
                        '{ echo "the ref $THIS_REF is no longer at $THIS_SHA"; exit 1; }\n'
                        "git checkout -q --detach FETCH_HEAD\n",
                        "git checkout -q --detach FETCH_HEAD\n"
                        'test "$(git rev-parse FETCH_HEAD)" = "$THIS_SHA" || '
                        '{ echo "the ref $THIS_REF is no longer at $THIS_SHA"; exit 1; }\n',
                    ),
                ),
                "before git checkout",
            ),
            (
                "non-detached checkout",
                lambda j: j["steps"][0].__setitem__(
                    "run", j["steps"][0]["run"].replace("git checkout -q --detach FETCH_HEAD", "git checkout -q FETCH_HEAD")
                ),
                "detached git checkout",
            ),
            (
                "persisting token via git config",
                lambda j: j["steps"][0].__setitem__("run", j["steps"][0]["run"] + "git config http.extraHeader x\n"),
                "git config",
            ),
            (
                "echoing FORGE_TOKEN",
                lambda j: j["steps"][0].__setitem__("run", j["steps"][0]["run"] + 'echo "$FORGE_TOKEN"\n'),
                "$FORGE_TOKEN once",
            ),
            (
                "token leaked to C7 step",
                lambda j: j["steps"][2]["env"].__setitem__("EXTRA", "${{ github.token }}"),
                "unexpected github.token",
            ),
            (
                "gitea.token leaked to C7 step",
                lambda j: j["steps"][2]["env"].__setitem__("EXTRA", "${{ gitea.token }}"),
                "unexpected gitea.token",
            ),
            (
                "token in job-level env",
                lambda j: j["env"].__setitem__("TOKEN", "${{ github.token }}"),
                "job key 'env'",
            ),
            (
                "gitea.token in job-level env",
                lambda j: j["env"].__setitem__("TOKEN", "${{ gitea.token }}"),
                "job key 'env'",
            ),
            (
                "gitea.token in token-holding step run script",
                lambda j: j["steps"][0].__setitem__("run", j["steps"][0]["run"] + "echo '${{ gitea.token }}'\n"),
                "gitea.token must not appear in run script",
            ),
            (
                "gitea.token in unexpected env key of token-holding step",
                lambda j: j["steps"][1]["env"].__setitem__("EXTRA", "${{ gitea.token }}"),
                "gitea.token in unexpected env key",
            ),
            (
                "mixed-case GitHub.Token leaked to C7 step",
                lambda j: j["steps"][2]["env"].__setitem__("EXTRA", "${{ GitHub.Token }}"),
                "unexpected GitHub.Token",
            ),
            (
                "mixed-case GITEA.TOKEN in job-level env",
                lambda j: j["env"].__setitem__("TOKEN", "${{ GITEA.TOKEN }}"),
                "job key 'env'",
            ),
            (
                "mixed-case GITEA.TOKEN in token-holding step run script",
                lambda j: j["steps"][0].__setitem__("run", j["steps"][0]["run"] + "echo '${{ GITEA.TOKEN }}'\n"),
                "GITEA.TOKEN must not appear in run script",
            ),
            (
                "mixed-case GitHub.Token in unexpected env key of token-holding step",
                lambda j: j["steps"][1]["env"].__setitem__("EXTRA", "${{ GitHub.Token }}"),
                "GitHub.Token in unexpected env key",
            ),
            (
                "secret referenced in checkout",
                lambda j: j["steps"][0]["env"].__setitem__("EXTRA", "${{ secrets.FOO }}"),
                "secrets reference is forbidden",
            ),
        ]

        for desc, mutate, expected in cases:
            with self.subTest(desc):
                mutated = copy.deepcopy(base)
                mutate(mutated)
                violations = check_repo_safety_violations(mutated)
                self.assertTrue(any(expected in v for v in violations), f"{desc}: expected {expected!r} in {violations}")

    def test_forges_c7_lines_build_the_query_the_bazel_job_runs(self):
        tag_line = """tag() { printf '(\\\\[|, )%s(,|\\\\])' "$1"; }"""
        old_line = '''query "attr(tags, \\"$(tag gpu)\\", //...) except attr(tags, \\"$(tag external)\\", //...)"'''
        new_line = (
            '''query "attr(tags, \\"$(tag gpu)\\", //...) except attr(tags, \\"$(tag external)\\", //...) '''
            '''except attr(tags, \\"$(tag gpu-cached)\\", //...)"'''
        )
        c7 = step(GITEA, "check-repo", "forge's C7 is the query the bazel job runs (gitea)")["run"]
        self.assertEqual(
            c7,
            f"script={FORGE_CHECK}\n"
            'has() { grep -qF -- "$1" "$script"; }\n'
            "has \"$(sed -n 1p <<'TAG'\n"
            f"{tag_line}\n"
            "TAG\n"
            ")\" || { echo \"forge's C7 no longer has its tag helper\"; exit 1; }\n"
            "if has \"$(sed -n 1p <<'OLD'\n"
            f"{old_line}\n"
            "OLD\n"
            ")\"; then\n"
            '  echo "forge\'s C7 is the old query: gpu except external"\n'
            "elif has \"$(sed -n 1p <<'NEW'\n"
            f"{new_line}\n"
            "NEW\n"
            ")\"; then\n"
            '  echo "forge\'s C7 is the new query: gpu except external except gpu-cached"\n'
            "else\n"
            '  echo "forge\'s C7 is neither the old query nor the new one"\n'
            "  exit 1\n"
            "fi\n",
        )
        self.assertEqual(render_forge_c7([tag_line, old_line]), FORGE_C7)
        self.assertEqual(render_forge_c7([tag_line, new_line]), FORGE_C7_NEW)

        with tempfile.TemporaryDirectory() as tmp:
            script_path = os.path.join(tmp, "forge", "build", "scripts", "check-repo.sh")
            os.makedirs(os.path.dirname(script_path))
            env = {"RUNNER_TEMP": tmp, "PATH": "/usr/bin:/bin"}
            cases = [
                (
                    "old C7 query",
                    f"{tag_line}\n{old_line}\n",
                    0,
                    "forge's C7 is the old query: gpu except external",
                ),
                (
                    "new C7 query",
                    f"{tag_line}\n{new_line}\n",
                    0,
                    "forge's C7 is the new query: gpu except external except gpu-cached",
                ),
                (
                    "missing tag helper",
                    f"{old_line}\n",
                    1,
                    "forge's C7 no longer has its tag helper",
                ),
                (
                    "neither query",
                    f'{tag_line}\nquery "attr(tags, \\"$(tag gpu)\\", //...)"\n',
                    1,
                    "forge's C7 is neither the old query nor the new one",
                ),
            ]
            for desc, body, expected_rc, expected_out in cases:
                with self.subTest(desc):
                    with open(script_path, "w", encoding="ascii") as f:
                        f.write(body)
                    result = subprocess.run(
                        ["/usr/bin/bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", c7],
                        env=env,
                        capture_output=True,
                        text=True,
                    )
                    self.assertEqual(result.returncode, expected_rc, result.stderr or result.stdout)
                    self.assertIn(expected_out, result.stdout)

    def test_no_job_runs_a_check_repo_script_of_the_checkout(self):
        # The code under test must not supply its own checker: every check-repo.sh named is the one fetched from forge.
        for doc, name in ((GITEA, "gitea"), (GITHUB, "github")):
            for job, body in local_jobs(doc).items():
                for s in body["steps"]:
                    run = s.get("run", "")
                    self.assertEqual(run.count("check-repo.sh"), run.count(FORGE_CHECK), f"{name}: {job}")

    def test_every_bazel_input_runs_the_bazel_jobs(self):
        # The jobs run when `any` is set: every Rust, Cargo, BUILD, MODULE, .bazel* and generator file sets it, and so
        # does a document that a crate's target reads (its BUILD file names it in `data`).
        audit = "docs/specs/audit.md"
        graph = affected.Graph(
            {"euhedral-core": "euhedral-core"},
            {"euhedral-core": set()},
            {audit: {"euhedral-core"}},
        )
        inputs = [
            "euhedral-core/src/lib.rs", "euhedral-core/tests/new_test.rs", "euhedral-core/examples/e.rs",
            "euhedral-core/benches/b.rs", "euhedral-core/build.rs", "euhedral-core/Cargo.toml", "euhedral-core/README.md",
            "euhedral-core/src/notes.md", "euhedral-core/BUILD.bazel", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml",
            "mise.toml", "BUILD.bazel", "MODULE.bazel", "MODULE.bazel.lock", "cargo-bazel-lock.json", ".bazelrc", ".bazelversion", ".bazelignore",
            ".gitattributes", "build/module/MODULE.bazel", "build/module/platforms/BUILD.bazel", "docs/x/BUILD.bazel",
            "bazel_gen.toml", "build/module/bazel-gen/src/lib.rs", ".gitea/workflows/ci.yml", audit,
        ]
        for f in inputs:
            crates, everything, reason = affected.affected(graph, [f])
            out = affected.outputs(graph, crates, everything, reason)
            self.assertEqual(out["any"], "true", f)
            self.assertEqual(out["euhedral_core"], "true", f)
        for doc in (GITEA, GITHUB):
            self.assertTrue(doc["jobs"]["bazel"]["if"].startswith("needs.changes.outputs.any == 'true'"))
            self.assertTrue(doc["jobs"]["bazel-release"]["if"].startswith("needs.changes.outputs.any == 'true'"))
        self.assertEqual(GITEA["jobs"]["check-repo"]["if"], "needs.changes.outputs.any == 'true'")


class WikiSync(unittest.TestCase):
    def test_wiki_sync_workflows_are_hardened_and_forge_agnostic(self):
        # Both steps use the job token. The Gitea job's token needs the `wiki` permission to push the wiki repository.
        specs = [
            (".gitea/workflows/wiki-sync.yml", "sync-gitea-wiki", "arbiter-docker", False, {"contents": "write", "wiki": "write"}),
            (".github/workflows/wiki-sync.yml", "sync-github-wiki", "ubuntu-latest", True, {"contents": "write"}),
        ]
        for path, job_name, runner, has_timeout, permissions in specs:
            with self.subTest(path):
                with open(os.path.join(ROOT, path), encoding="ascii") as f:
                    raw = f.read()
                self.assertNotIn("localhost", raw)
                self.assertEqual([u for u in re.findall(r"[\w+.-]*://\S*", raw)], [])
                self.assertNotRegex(raw, r":(8929|18929|2224|12224|3002|13002)\b")
                self.assertIsNone(SECRETS.search(raw))

                doc = load(path)
                self.assertEqual(doc["name"], "wiki-sync")
                self.assertEqual(doc["permissions"], permissions)
                self.assertEqual(doc["on"]["push"]["branches"], ["main"])
                self.assertIn("wiki/**", doc["on"]["push"]["paths"])
                self.assertIn("scripts/ci/publish_wiki.py", doc["on"]["push"]["paths"])
                self.assertIn(path, doc["on"]["push"]["paths"])
                self.assertIn("workflow_dispatch", doc["on"])

                job = doc["jobs"][job_name]
                self.assertEqual(job["runs-on"], runner)
                self.assertEqual(job["defaults"], {"run": {"shell": ABSOLUTE_SHELL}})
                if has_timeout:
                    self.assertIn("timeout-minutes", job)
                else:
                    self.assertNotIn("timeout-minutes", job)

                checkout, publish = job["steps"]
                for s in (checkout, publish):
                    self.assertEqual(set(s), {"name", "env", "run"}, s["name"])
                    self.assertEqual(s["env"]["PATH"], "/usr/bin:/bin", s["name"])
                    self.assertNotIn("${{", s["run"], s["name"])
                    self.assertIsNone(FORGE_TOKEN.search(s["run"]), s["name"])
                    self.assertNotIn("git config", s["run"], s["name"])
                self.assertEqual(checkout["env"], CHECK_REPO_CHECKOUT_ENV)
                self.assertEqual(checkout["run"], CHECK_REPO_CHECKOUT_RUN)
                self.assertEqual(checkout["env"]["FORGE_TOKEN"], "${{ github.token }}")
                self.assertEqual(publish["env"]["FORGE_TOKEN"], "${{ github.token }}")


if __name__ == "__main__":
    unittest.main()
