# Cargo, Bazel & CI

RustEE builds and tests identically under Cargo and Bazel (`9.3.3`). Bazel drives CI builds, Clippy (Linux and Windows), unit/integration/doc tests, release-mode memory-ordering and graph-replay stress tests, GPU device tests, and Miri shards with Bazel action and test caching. Cargo handles `rustfmt`, `rustdoc`, the Android target compile check, and `loom`.

## Toolchain Pinning

Rust `1.100.1` (`edition = "2024"`, `resolver = "3"`, `profile = "default"`) is pinned in four places across three files, verified by `bash scripts/ci/workspace_checks.sh` by [`tests/toolchain_pin.rs`](../../../tests/toolchain_pin.rs):

1. [`mise.toml`](../../../mise.toml): `rust = { version = "1.100.1", profile = "default" }`
2. [`rust-toolchain.toml`](../../../rust-toolchain.toml): `channel = "1.100.1"`, `profile = "default"`
3. [`MODULE.bazel`](../../../MODULE.bazel): `rust.toolchain(versions = ["1.100.1"])`
4. [`MODULE.bazel`](../../../MODULE.bazel): `rust_host_tools.host_tools(name = "rust_host_tools_pinned", version = "1.100.1")`, referenced by `crate.from_cargo(host_tools = "@rust_host_tools_pinned", ...)`

Bumping the Rust toolchain requires updating all four locations and running `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update`. The Miri targets use a separate Bazel toolchain transition pinned by [`scripts/ci/miri-toolchain`](../../../scripts/ci/miri-toolchain).

## Bazel Build Generation (`@euhedral_build//bazel-gen`)

Every `BUILD.bazel` file in the repository begins with `# @generated` and is produced from `cargo metadata --no-deps --format-version 1` and crate `[lints]` tables by `@euhedral_build//bazel-gen` ([`build/module/bazel-gen/README.md`](../../../build/module/bazel-gen/README.md)), configured by [`bazel_gen.toml`](../../../bazel_gen.toml). Never edit `BUILD.bazel` files by hand or add stray `BUILD` files.

### Mandatory Regeneration & Lock Repin Commands

Whenever you modify any `Cargo.toml` (dependencies, features, lints, targets), add or remove an integration test (`tests/*.rs`), binary (`src/bin/*.rs`), or example (`examples/*.rs`), or update `Cargo.lock` / `MODULE.bazel`:

```sh
# 1. Refresh Cargo.lock, cargo-bazel-lock.json, and MODULE.bazel.lock (when deps/features/manifests changed)
CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update

# 2. Regenerate all BUILD.bazel files from Cargo metadata
bazel run //:gazelle

# 3. Verify zero drift
bazel run //:gazelle -- -mode=diff
bazel test //:bazel_gen_stale_test
```

Adding a private `.rs` module file inside `src/` (or under `tests/common/`) requires **no** `BUILD.bazel` regeneration because target sources use intra-package globs, unless the new file introduces cross-package `#[path]` or literal `include_str!` / `include_bytes!` / `include!` paths outside its directory (which `bazel-gen` resolves automatically into `srcs` / `compile_data` and `exports_files`).

**Why repinning is strictly enforced:** Because `MODULE.bazel` sets `lockfile = "//:cargo-bazel-lock.json"` (required so downstream Bazel modules can depend on `@euhedral_rustee`), `rules_rust` treats the crate hub as reproducible and omits `Cargo.toml` digests from `MODULE.bazel.lock`. A local `bazel build` would otherwise silently ignore stale `cargo-bazel-lock.json` entries. Two gates close this gap:
- `//:bazel_gen_stale_test` compares the non-member package/version set of `Cargo.lock` bidirectionally against `cargo-bazel-lock.json`.
- CI's `bazel` job runs `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` on a scratch copy and fails if `cargo-bazel-lock.json`, `MODULE.bazel.lock`, or `Cargo.lock` changes by a single byte.
- `.gitattributes` pins `eol=lf` on all `BUILD.bazel`, `*.bzl`, `MODULE.bazel*`, `cargo-bazel-lock.json`, and `Cargo.*` files so Windows checkouts match byte-for-byte.

### The Three Feature Worlds

Within any Bazel target's dependency graph, every workspace crate must come from the same feature world so rustc never links two distinct feature builds of the same crate (e.g., `euhedral_graph` with and without `testing`):

| World | Feature Resolution | Generated Library Target | Test / Example Targets & Tags |
|---|---|---|---|
| **Production** | Each crate's own `default` features; zero dev-dependencies | `//<crate>:<crate>` | Binaries whose `required-features` are met; guarded against warnings by Bazel Clippy (`--config=clippy`). |
| **Testing** | `cargo test --workspace` union (defaults + all workspace dev-dependency features: `euhedral-graph/testing`, `euhedral-memory/fake`, `euhedral-gpu/{fake,test-hooks}`) | `//<crate>:<crate>_testing` (or `alias` when identical to production) | `unit_test`, `doc_test`, `<name>_test`, `<bin>_bin_test`. Run by `bazel test //...`. |
| **CUDA Testing** | Testing world + `cuda` on every crate declaring it (`euhedral-memory`, `euhedral-gpu`) | `//<crate>:<crate>_cuda_testing` | `unit_cuda_test`, `doc_cuda_test`, `<name>_cuda_test`, and `required-features = ["cuda"]` examples (`graph_replay`, `alloc_sweep`, `copy_rate`). Compiled by `bazel build //...`; every test resolving `euhedral-memory/cuda` is automatically tagged `gpu` and `external`. |

`rules_rust` `rust_test(crate = ...)` and `rust_doc_test` do **not** inherit `crate_features` from their library target, and any `check-cfg` lint enables strict cfg checking; `bazel-gen` therefore emits explicit `crate_features` and a complete `rust_lint_config` (`feature`, `test`, `docsrs`, `loom`) on every target.

### `[package.metadata.bazel]` Keys and Test Sandbox Rules

Cargo ignores `[package.metadata.bazel]`, which supplies Bazel-specific target attributes:

- `cpus = 4` (used on `euhedral-graph`'s `credit_graph`): emits `tags = ["cpu:4"]` so Bazel's scheduler reserves four cores when running tests in parallel.

**Test temporary directories and binary paths under Bazel:**
- Bazel compiles integration tests with `CARGO_TARGET_TMPDIR=unused-under-bazel`. Tests writing scratch files must check `std::env::var_os("TEST_TMPDIR")` at run time first (falling back to Cargo's target scratch directory when unset; see `tests/common/scratch.rs` in `euhedral-io` and `euhedral-gpu`).
- `env!("CARGO_BIN_EXE_<bin>")` is a runfiles-relative path under Bazel rather than an absolute path; canonicalize it before changing directories.

### Windows 260-Character Linker Path Budget

MSVC `link.exe` refuses input paths of `260` characters or longer. Doctests link toolchain `.rlib`s from inside their runfiles tree (`<output_base>/execroot/_main/bazel-out/<cpu>-<mode>/bin/<package>/doc_test.rustdoc_test.bat.runfiles/...`). With [`bazelrc`](../../../.bazelrc)'s Windows flags (`--platforms=@euhedral_build//platforms:windows_x86_64`, `--experimental_platform_in_output_dir`, `--experimental_override_platform_cpu_name=...=w`, `--compilation_mode=dbg`, producing `bazel-out/w-dbg`) and `startup --output_base=C:/b` in personal `user.bazelrc`, the longest workspace package (`euhedral-data-structures`, 24 chars) reaches **256 of 260 characters**. Never introduce a workspace crate name longer than **27 characters** (`>= 28` characters overflows `260` and fails Windows linking with `LNK1181`).

## CI Pipeline and Merge Hygiene

[`.gitea/workflows/ci.yml`](../../../.gitea/workflows/ci.yml) and `.github/workflows/ci.yml` are structural twins verified by [`scripts/ci/test_workflow_twins.py`](../../../scripts/ci/test_workflow_twins.py):

1. **`changes` ([`scripts/ci/select_checks.py`](../../../scripts/ci/select_checks.py)):** On Gitea, a push to `main` first checks (`scripts/ci/merge_push.py`) that the pushed commit is the merge commit of a merged pull request, that it merges the previous main and the pull request head and adds nothing of its own, and that the Actions record shows the head's `ci.yml` run and its `ci-ok` job succeeded. The verified merge skips repeated verification jobs. Advisory analysis and evidence reporting can still run. Other pushes and pull requests select the applicable checks. The picker reuses trusted passes keyed by configured Bazel actions and execution inputs. Missing evidence keeps checks eligible, and manual dispatch runs the full checks. The wiki sync is its own workflow and still runs on every push to `main`. Emits Miri seed ranges for the current definitions and retains prior definitions when a shard changes or is removed.
2. **`cargo-checks` (Linux only):** Runs only the Cargo checks Bazel does not cover: `cargo fmt --all --check`, `euhedral-net` Android (`aarch64-linux-android`) compile check, `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps` (including `--features cuda` for `euhedral-memory` and `euhedral-gpu`), and Linux `loom` models (plus `--no-run` loom compile checks on comment-only changes).
3. **`bazel` & `check-repo`:** Verifies vendored `build/module` against forge's registry (`check_vendored_module.py`), verifies lock freshness (`CARGO_BAZEL_REPIN=1`), verifies `bazel run //:gazelle -- -mode=diff`, runs Bazel Clippy (`--config=clippy`, grouping per-crate `clippy.toml` overrides across production, testing, and CUDA worlds), runs `bazel test //... --config=ci`, runs `--config=release` stress tests (`euhedral-core`, `euhedral-graph`, `euhedral-gpu`), and checks that every `gpu`-tagged target is also `external` (C7). Reused test and lint passes leave the vendored-module, lockfile, generated BUILD file, and C7 checks eligible under their workflow rules.
4. **`device-bazel` (Gitea, `arbiter-gpu-bazel`)** runs `bazel test --config=ci --config=gpu --local_test_jobs=1` for device targets in memory, GPU, and media. Reuse requires a matching GPU and driver/runtime fingerprint. An unavailable or changed fingerprint runs the full device test selection on a scheduled worker. `EUHEDRAL_DEVICE_REQUIRED=1` makes missing required device inputs fail the tests.
5. **`miri`:** Runs one explicit Bazel test per selected shard and seed range. On Gitea, verified passes remove matching rows before runner allocation. Bazel caches the pinned sysroot action and test results. On a result miss, each shard compiles its selected tests offline in its own Cargo scratch directory. Separate seed ranges can repeat compilation. GitHub's default-branch warmup populates the Bazel disk cache with build outputs, including the sysroot. Gitea uses its CI Bazel store.
6. **`verus`:** Runs the weak-memory, data-structures, and core release proof roots as separate jobs. Each root builds the staged dependencies it needs, checks the release verification receipts, and audits its VIR. The weak-memory job also runs the proof probes. Workspace checks validate the proof inventory and Objective classifications even when all proof roots reuse earlier passes. On Gitea, trusted passes for the same proof inputs and execution parameters remove their roots from the scheduled matrix.
7. **`windows-bazel` / `bazel-windows`** runs native Clippy and Bazel tests on `windows_x86_64`. Gitea computes ordinary test and lint digests inside the executing VM, using `FORGE_WINDOWS_IMAGE=sha256:<64 lowercase hexadecimal digits>` from the runner. Missing fingerprints or trusted history keep the full Windows checks eligible. The explicit CUDA and IoRing probes run on every scheduled Windows job.
8. **`ci-ok`** is the required branch-protection check. A failed or canceled required job fails the gate. Forge cancels the run after a required Linux job fails. The Windows failure step cancels outside protected main. Digest and picker failures leave the full checks eligible. On protected main, the attester can still read completed outcomes after cancellation. If Forge must cancel before reporting the failed job because its cancel bot is unavailable, the job is marked canceled and its results produce no attestations.

**Git history contract:** Repository history is semi-linear (`branch` must contain `main`). Update feature branches via `git fetch gitea && git merge gitea/main` -- never rebase or force-push an open PR branch.
