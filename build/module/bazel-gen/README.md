# euhedral-bazel-gen

Generates a Cargo workspace's Bazel build files from its Cargo manifests, so the two builds cannot drift apart
(build/CONTRACTS.md, C6). It ships in the `euhedral_build` module as `@euhedral_build//bazel-gen`; every Rust repo on the
forge runs the same generator, configured by its own `bazel_gen.toml`. Its tests live in forge's `build/bazel-gen/`.

## Adopting it

The repo depends on `euhedral_build` and `rules_rust` (C4) and has a `crate.from_cargo` hub over its workspace. Its first
root `BUILD.bazel` is these two lines; the first `bazel run //:gazelle` replaces it with the generated one:

```starlark
load("@euhedral_build//bazel-gen:defs.bzl", "bazel_gen")

bazel_gen(name = "gazelle")
```

The generated root file holds `//:gazelle` and `//:bazel_gen_stale_test`, so `bazel test //...` runs the stale check.

## Use

```text
bazel run //:gazelle                 # write every BUILD.bazel
bazel run //:gazelle -- -mode=diff   # write nothing; fail and name the stale files
bazel test //:bazel_gen_stale_test   # the same check as a test (part of //...)
```

Run it after adding, removing or renaming a crate, a target, a dependency or a feature, and commit the BUILD files. After
editing a `Cargo.toml` or `Cargo.lock`, also repin the crate hub and commit its lock; the stale test checks that lock
unless `lock_check = false`, in one of two modes:
- a hub without a `lockfile` (`crate.from_cargo(cargo_lockfile = ..., manifests = [...])`): `MODULE.bazel.lock` records
  each manifest's digest, and the test checks each recorded manifest and `Cargo.lock` against the workspace. Repin with
  `bazel mod deps --lockfile_mode=update`.
- a hub with `lockfile = "//:cargo-bazel-lock.json"` (needed when another module uses the repo: rules_rust refuses a
  non-root hub without one): `MODULE.bazel.lock` records no manifests, so set `[root] crate_lock` to that file; the test
  then checks, in this order of what it can see: every crate of the lock is a package of `Cargo.lock` at the same
  version; the members' `name version` equal the lock's `workspace_members`; and every non-optional dependency a member
  declares (normal, build or dev) that is active on the target triples the lock records (the values of its
  `conditions`) is a crate of the lock at the exact version that member's own `dependencies` entry in `Cargo.lock` names,
  with every feature that member's dependency declaration turns on among the crate's resolved features. A git crate must
  be built from the revision `Cargo.lock` names (`source = "git+...#<sha>"` against the lock's `repository.Git.commitish.Rev`),
  and a registry crate must have the `checksum` `Cargo.lock` records (against `repository.Http.sha256`). Only `[[package]]`
  tables of `Cargo.lock` are read: a `[[patch.unused]]` or `[metadata]` table at its end is not a package.
  Packages of `Cargo.lock` that crate_universe leaves out (other platforms' crates, crates behind features nothing
  enables) are not demanded. An optional dependency a member's features turn on is demanded, as the world model resolves them (each member's `default`, plus the features other members' dependency declarations request of it, dev-dependencies included; the device world is not): its features too, unified across every edge that requests them. With a
  cfg-gated member dependency, the platforms are the hub's `supported_platform_triples` in MODULE.bazel (the `from_cargo`
  call whose `lockfile` is `crate_lock`; the lock's own `conditions` are not a record of them). It must be a literal list
  of strings: none, a non-literal one, or a triple the generator cannot evaluate (not Linux, Windows or Android) is an
  error. `[root] crate_lock` must be the hub's own `lockfile =` in
  `MODULE.bazel` (the generator refuses it otherwise, and the stale test carries `MODULE.bazel` in its data). Repin with
  `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update`.
  Not seen: a transitive crate that appeared without any locked crate changing version, a feature or optional
  dependency that only the device world turns on. The lock's own `checksum` is crate_universe's digest of its inputs, which the generator cannot
  recompute; crate_universe itself compares it when it loads a hub with `lockfile =`.

Never edit a generated file by hand, and add no BUILD file of your own inside the workspace. A stale file fails the stale
test; a BUILD file the generator did not write is seen only by `bazel run //:gazelle -- -mode=diff`, which walks the real
tree (the test reads a runfiles copy). check-repo (C6) therefore fails a root that loads this generator unless a workflow
calls the shared Bazel gate with a literal `stale-build: gazelle` or runs the diff mode in a `run:` line of its own (workflows read at the checkout's top; the diff runs in CI; `--skip-c7` does not skip this),
and it runs the diff itself when Bazel is there, naming `not generated: <file>` (`--skip-c7` skips only that run, loudly).

Arguments, each also read from the environment: `-mode=fix|diff` (`BAZEL_GEN_MODE`), `-config=PATH`
(`BAZEL_GEN_CONFIG`, instead of the root's `bazel_gen.toml`), `-lock=PATH` (`BAZEL_GEN_LOCK`, also check that lock).

## `bazel_gen.toml`

Optional; every key has a default, and an unknown key or a value of the wrong type is refused. The file is not called
`bazel-gen.toml` because Bazel leaves the root's `bazel-*` entries out of the execroot, so the stale test could not read
it. The example is forge's `build/bazel-gen/examples/workspace.toml`.

```toml
header = "# @generated ..."    # the first line of every file
crates = "crates"              # the crate_universe hub of third-party crates (`@crates//:name`)

[root]
exports = ["Cargo.lock", "Cargo.toml", "MODULE.bazel", "MODULE.bazel.lock"]  # exports_files; add rust-toolchain.toml etc.
gazelle = true                 # emit //:gazelle and //:bazel_gen_stale_test
lock_check = true              # the stale test also checks the crate hub's lock (see Use)
crate_lock = "cargo-bazel-lock.json"  # the hub's `lockfile`, if it has one: check it instead of MODULE.bazel.lock
filegroups = { testdata = ["testdata/**"] }  # root filegroups, for tests that name them
keep = ["ci/gpu"]              # hand-written packages the generator leaves alone (see below)

[device]                       # the graphics-card feature(s): tags derived from them; a device world only with member or [external.crates]
member = "example-memory"     # the member whose feature opens the card (the producer); a consumer of it has none
external = ["example-memory"] # external crates (checked against [external.crates]); kept for existing configurations
feature = "cuda"
also = ["vulkan"]              # more device features; a crate resolved with any of them opens the card
production = true              # also build the device-production world (see "The device-production world"); default false

[external.crates]              # git dependencies built by another Bazel module
example-core = "@euhedral_example//example-core"   # -> @euhedral_example//example-core:example_core<suffix>
example-gpu = { package = "@euhedral_example//example-gpu", worlds = { device = "_testing" } }  # per crate

# A crate of `Cargo.lock` from a git repository that a mapped crate also comes from (compared without scheme, `.git`,
# `?rev=` and `#sha`; the source `Cargo.lock` resolved the member's dependency to, which a `[patch]` may change) must be
# mapped too: left to the crate hub it would build a second copy of that module, so generation
# fails naming the crate. The same holds for a crate a hub crate reaches through the lock's `dependencies` (the failure
# names the path, `hub-crate -> ... -> crate`), the mapped crate itself included: nothing links a hub crate's dependency
# to the mapped label. The walk starts at the lock entries the member's own `dependencies` name. The generator reads `Cargo.lock` for this whenever `[external.crates]` is set and refuses to
# load without it, or when a `dependencies` entry of the lock names no package of it (a stale or hand-edited lock:
# regenerate it); `bazel_gen_stale_test` always has `//:Cargo.lock` in its data (keep it in `[root] exports`).

[external.worlds]              # the label suffix of each world's build of an external crate
production = ""
testing = "_testing"
device = "_cuda_testing"
device_production = "_cuda"    # only read with `[device] production = true`; default `_<device feature>`
# a suffix is "", "_testing" or "_<device feature>_testing" (the targets the other module's generator writes), and, for
# device_production, "_<a feature [device] names>"; any other is refused

[packages.my-crate]
compile_data = ["kernels/**"]              # globs for every target's compile_data (include_str! and the like)
test_data = ["//:testdata", "Cargo.toml"]  # labels for the tests' data and compile_data; sets CARGO_MANIFEST_DIR
build_script_env = { CUDA_HOME = "/opt/cuda" }   # the build script's `build_script_env` (what it reads from the machine)
build_script_data = ["kernels/**"]         # the build script's `data`: globs of package files, and labels (`//`, `@`, `:`) of files it reads
build_script_tags = ["external", "gpu"]    # tags of the build script target only (a package without a build.rs refuses all four)
build_script_uncached = true               # the build script is never cached (it reads what no build_script_env value names)
card_tests = false                         # true: this package's tests (and its dependents') open the card; false: its own never do
```

`[root] keep` names directories whose hand-written `BUILD.bazel` or `BUILD` the generator leaves alone: it neither
reports the file as `not generated`, nor writes nor deletes it, and every generated test (unit, doc and integration
tests, and the per-world test copies of a binary) gets `visibility = ["//<dir>:__pkg__", ...]`, one entry per kept
directory, so the kept package can depend on them without `--nocheck_visibility`. Binaries and libraries are public
already. With no `keep`, nothing changes in any generated file. Generation fails, naming `keep` and the directory, when an
entry is listed twice, or when a kept directory is a member directory or inside one (the generator writes that BUILD
file). When the generator walks the real tree (`bazel run //:gazelle`, with or without `-mode=diff`) it also fails when
the directory is listed in `.bazelignore` (Bazel does not see it), has no BUILD file, or holds a file one of the
`[root] filegroups` globs matches: a BUILD file makes its directory a package and cuts the root package's globs, so the
root filegroup would silently lose that file. The stale test runs on a runfiles copy that holds no kept package, so it
makes only the member checks.

A renamed git dependency (`k = { workspace = true, features = [...] }` over a workspace `k = { package = "p", git = ... }`)
picks its world through its own entry: an `[external.crates]` entry named by the key (`k = { package = "@m//p", worlds =
{ ... } }`), else the package's entry. That is how one package appears in two feature sets: the package's entry and the
key's entry give two suffixes. The target is always the package's crate name, never the key's.

**The graphics card.** `[device] feature` (and `also`) name the features that open it. The generator derives which tests do
and tags them; the configuration names no crate. A test, binary test or doc test opens the card, in every world, when its
resolved graph links a crate that is resolved with a device feature on: any member (its own `cuda`, a dependency's request,
a `default` that includes it), a crate of another module, or a third-party crate:

```toml
[device]
feature = "cuda"      # nothing else: a test that links any crate resolved with `cuda` is tagged gpu and external
```

**Third-party crates need the crate hub's lock.** When `[device]` is declared and any member depends on a third-party
crate that `[external.crates]` does not map, `[root] crate_lock` must name crate_universe's own lock, or the generator
refuses: Cargo.toml of a member says only what a member asks of a crate, not which features Cargo unified onto it
(defaults, features that enable features) or which crates it links, so card tests would be left untagged. The recipe:
1. in `MODULE.bazel`, `crate.from_cargo(..., lockfile = "//:cargo-bazel-lock.json")`;
2. `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` writes the file (commit it; repin after every `Cargo.toml` or
   `Cargo.lock` edit, as in Use);
3. `[root] crate_lock = "cargo-bazel-lock.json"` in `bazel_gen.toml`, and `lock = "cargo-bazel-lock.json"` in the root's
   `bazel_gen_stale_test` (the generator writes the call from `bazel_gen.toml`, but name the file in `data`/`lock` of any
   hand-written one, which also needs `MODULE.bazel` in its `data` when `crate_lock` is set (`gazelle = false`); with `lock_check = false` the generated test carries the file in `data`): the stale test reads it, and a missing file is an error naming it.

The generator then reads each crate's resolved features (defaults and enabled features included) and the crates it links, so
a test that links A is tagged when A links B that has the feature, together with the members' own requests. A workspace with
`[device]` and no third-party dependencies needs no lock. Over-tagging is the safe error.

With neither `member` nor `[external.crates]` there is no device world to build; with them the device world adds the
features to every member that declares them. The testing world refuses the device member, or a crate of another module
(its `_testing` label has no device build), resolved with a device feature. A declared feature that nothing resolves is
refused (stale).

Two per-package overrides, for what the generator cannot see; both name a workspace member:
- `[packages.p] card_tests = true`: the package's tests, and those of every package whose graph links it, open the card
  (a crate that loads the driver directly and declares no device feature).
- `[packages.p] card_tests = false`: the package's own tests never do, though they link a crate resolved with a device
  feature (a package that only names the type). It undoes only the tags derived from such crates: the device member's and
  the device world's tags stay. It is an unchecked declaration: nothing stops such a test from opening the card, and a test
  that skips when it finds no card passes. A `false` on a package nothing tags is refused.

A consumer chooses the feature world of an external crate it takes with `default-features = false` and its own features
by the suffix: the production world links `<label>`, the testing world `<label>_testing`, and the device world
`<label>_cuda_testing` (or the crate's own `worlds`). A member's `x/f` on an external crate is recorded; on any other
third-party crate it is refused.

### The device-production world

`[device] production = true` adds a fourth world: production (no dev-dependencies, no tests) plus the device feature
(`[device] feature` only, never the `also` features, which are test features) on every member that declares it. It is for a consumer that links the device build of a
library (a publisher builds `<crate>_cuda` so that another module's device binary can depend on it) without the testing
world's dev-dependency features.

- `<crate>_<feature>` (`dev_cuda`): the library in that world; an `alias` of `<crate>` when its features, dependency
  targets and build script equal the production world's, so every crate has the name. Its external crates link the
  device_production suffix (`_<feature>` unless `[external.worlds] device_production` or the crate's `worlds` says
  otherwise).
- `<bin>_<feature>` (`show_cuda`): a binary, public like the binary, only where its features or dependency targets differ
  from the one built in the first world with its required features.
- Nothing in this world gets a `gpu` or `external` tag and it builds no tests (the device testing world still does). A
  `build_script_tags` of a package stays on every copy of its build script, as the package's own declaration.
- It needs a device world (`member` or `[external.crates]`); without the key nothing changes.

## What it writes

It reads `cargo metadata --no-deps` and each member's `[lints]` (or, with `[lints] workspace = true`, the root's
`[workspace.lints]`), which the metadata does not carry, and writes one `BUILD.bazel` per member and the root's. Each
member's file has:

- `lints`, a `rust_lint_config` with the lint tables and the cfg names Cargo declares (`feature` with the crate's
  features, `test`, `docsrs`, and the names of `unexpected_cfgs`'s `check-cfg`);
- `sources`, the manifest and target files, gathered at the root's `//:workspace_sources`;
- the library in each feature world: `<crate>` (production: the crate's defaults, as a consumer gets it),
  `<crate>_testing` (`cargo test --workspace`'s features) and, with `[device]`, `<crate>_<feature>_testing` (the
  testing world plus the device feature on every member that has it), and with `production = true`, `<crate>_<feature>`
  (the production world plus the device feature). A world whose features and dependency targets
  equal the previous world's is an `alias` of it (the testing-world variants below are never aliases: only a copy where
  features differ);
- the tests in each test world that needs its own: `unit_test`, `doc_test`, `<test>_test` and `<bin>_bin_test`, with
  `_<feature>` before `_test` in the device world (`unit_cuda_test`);
- the binaries in the first world with their required features (and `<bin>_<feature>` in the device-production world,
  where they differ), and the examples in the first test world with theirs.
  A test, example or binary whose required features no world turns on (the device world's included) is left out, as
  Cargo skips it, and the package's BUILD file ends with a comment naming its kind, its name and its features.

**Renamed dependencies.** A dependency whose key differs from its package (`package = "..."`, in any of the three
tables, through `workspace = true` too) gets rules_rust's `aliases`: the label of the real target mapped to the key with
`-` as `_`, as Cargo names the crate in code. It holds for members, crate_universe crates and mapped git dependencies.
`dep:k` and `k/f` in features refer to the key. A rename is not conditional on the OS (a `[target.*]` rename lists the alias
on every OS; the label is in `deps` only on its own).

**Shared libraries.** A library whose `crate-type` is `cdylib` with `lib` or `rlib` (in either order) is generated too: its
`<crate>` library is unchanged, and the production world also gets `<crate>_cdylib`, a `rust_shared_library` that carries
every attribute of the production library except its name: `crate_name`, `srcs`, `crate_root`, `compile_data`,
`crate_features`, `deps`, `aliases`, `edition`, `lint_config`, `version` and `visibility`. Bazel never reads a Cargo
`[profile.*]`, so a profile's settings such as `panic = "abort"` do not reach the shared library; such settings go in
Bazel flags or the toolchain. Its tests and binaries keep depending on the rlib. Any other crate type (`cdylib` alone,
`staticlib`, `dylib`, `proc-macro`) is refused.

**Build scripts.** A package with `build.rs` gets a `cargo_build_script` named `build_script` (`build_script_testing`,
`build_script_<feature>_testing`, `build_script_<feature>`: an alias of an earlier world's unless features or
build-dependencies differ), with
`srcs`, the package's features in that world as `crate_features`, its `[build-dependencies]` as `deps` and `aliases`
(mapped like normal ones, renames included), `links` from the manifest, and `build_script_env`, `data` and `tags` from
`bazel_gen.toml`. The package's library, binaries, tests and examples have it in `deps`, so `OUT_DIR` and the script's
directives reach them as rules_rust gives them. The script's inputs that Cargo cannot say (`kernels/**`, the variables it
reads) are `build_script_data` and `build_script_env`. A label in `build_script_data` (`@module//dir:file`, `//pkg:file`) is a
file of another package or module, and the script's `data` takes it as a label beside the globs. A consumer's own repository
rule can bring a file in and watch it, so a change to that file reruns only this script, where an `--action_env` variable
would rebuild every action. The script reads the path through a make variable:

```toml
[packages.gpu]
build_script_env = { LIB_PATH = "$(execpath @tool//:file)" }   # the file's path, read by the script
build_script_data = ["@tool//:file"]                            # the file is the script's input: its content
```

Only a script at `build.rs` is modelled. The script's tags are
its own: the library and tests do not inherit them. Two are derived, not configured: `external` on every target that has
`gpu`, and `no-cache` with `no-remote-cache` on a script whose `build_script_env` has an absolute path as a value
(`CUDA_HOME = "/opt/cuda"`: the script reads a tree outside the workspace that the action's inputs do not name, so a cached
result could outlive a change to it). The script still runs, and still finds the tree. A script that finds something
through a path no value names (a library through the loader's search path, `LD_LIBRARY_PATH` or the system's) is not
guessed at: set `build_script_uncached = true` on the package (`[packages.probe]`) to give it the same two tags. The key is
a boolean, and a package without a build script refuses it.

A dependency's `links` reaches the script as `DEP_<links>_*`: the script's `link_deps` lists the libraries of the package's
normal member dependencies whose own build script has `links`, and the crate hub's (or `[external.crates]`) label of each
normal third-party dependency whose entry in the crate lock (`[root] crate_lock`) has `links`. Without `crate_lock` a
third-party crate's `links` is unknown, and a script that reads its `DEP_<links>_*` sees the variable unset. With `crate_lock` set the generator reads the lock on every run, so write it (`CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update`) before the first generation.

**Build-dependency features.** Cargo's resolver 2 builds a build-dependency apart from the normal build, so a feature a
build script asks of a member does not turn it on for the library. The generator links one target of a member per world, so
a build-dependency edge asks for no feature in the world: when the build script needs a feature of a member (or one a
member of the build-dependency tree needs of another) that the member's normal build in that world lacks, the generator
refuses and names the member, the world and the features. Turn them on in the member's `default` when every world may have them; or, for a world only a dev-dependency or a device feature reaches, add a dev-dependency on the member with those features, or put them in the member's own device feature (a device feature never goes in `default`); `member/feature` on the build-dependency edge's own feature does not reach the normal build; or drop the need.

**`#[path]` across packages.** A `#[path = "..."]` in a package's `src/`, `tests/` or `examples/` is resolved as rustc
does (against the file's directory, plus the module names inside an inline `mod name { }`, and the file's stem first
when it is not a crate root or `mod.rs`), and so is one inside a file it names. A file of another member, or of no member
(it belongs to the nearest Bazel package above it, the root one when no BUILD file sits between), is listed by label in
the `srcs` of every target of the consuming package, and its owning package's generated BUILD file gets an `exports_files`
for exactly it, visible to the consumers and to the root (the stale test reads it). The generator writes no BUILD file in
a non-member directory. A path that leaves the workspace, a file under a `.bazelignore` entry (narrow `.bazelignore`:
list the other subdirectories instead of the directory) and a file in a Bazel package the generator does not write are
refused, naming the file. Every `include_str!`, `include_bytes!` and `include!` of a string literal (or of `concat!(env!("CARGO_MANIFEST_DIR"), "<literal>")`) in a member's `src/`, `tests/`, `examples/`, `benches/` or `build.rs` is resolved the same way, from the including file's directory: a file of the same package outside the includer's directory is a plain `compile_data` entry (`srcs` for `include!` of a source), one of another package or of the root is exported and listed by label, and a missing, ignored or outside file is refused naming the includer. A non-literal argument (`concat!(env!("OUT_DIR"), ...)`, a macro) is not read: name its files with the package's `compile_data` key. A `src/` file that `tests/` or `examples/` name is listed in their `srcs`. A file that `src/` reaches through `#[path]` or `include!`, directly or through a chain of them and wherever it lives, credits what it names to the `src/` targets too, as its own directory credits it. Only an attribute that starts a line is read.

**Binaries in integration tests.** A package with `[[bin]]` targets gives each integration test (`tests/*`) `data = [":<bin>"]`
and `rustc_env` `CARGO_BIN_EXE_<bin>` = `$(rootpath :<bin>)`, so `env!("CARGO_BIN_EXE_<bin>")` is the binary's path
relative to the runfiles root, where a test starts. It is relative, not absolute as under Cargo: a test that changes
directory or symlinks to it must make the path absolute first.

**Which binaries a test gets.** An integration test gets `data` and `CARGO_BIN_EXE_<bin>` only for the binaries whose
`CARGO_BIN_EXE_<bin>` it names (as a whole name, or through `cargo_bin!("<bin>")`, `cargo_bin_cmd!("<bin>")` or
`cargo_bin("<bin>")` of assert_cmd and snapbox: the macros build that name inside `env!`, the function reads it at run
time, so a test also gets it in `env`; `cargo_bin!()` with no name, or with `env!("CARGO_PKG_NAME")`, names the binary
called after the package) in its `srcs`: its root file, `tests/*/**/*.rs` (the shared modules and
other tests' directories, which every test's `srcs` list), the files of the package that `tests/` names by `#[path]` from
elsewhere (shared by every test, as in `srcs`) and the foreign files its `#[path]` and `include!` reach. A test that names none gets none, so running it builds no binary. No
`bazel_gen.toml` key overrides this: the name is a literal in the source (or in one of those calls), and one built another
way (`concat!`) fails to compile with `env!`, so it is never silently dropped.

**Tests and the stale test.** Under Bazel a test runs with `CARGO_TARGET_TMPDIR=unused-under-bazel`: it must read
`TEST_TMPDIR` at run time, not `env!("CARGO_TARGET_TMPDIR")`. `bazel_gen_stale_test` always carries the tag `stale-build`
(set in `defs.bzl`), which the ci repo's bazel gate selects with `stale-build: tested`.

**Tags.** A test whose graph links a crate resolved with a device feature (any world), a package marked
`card_tests = true`, or (in the device world) any crate of
`[external.crates]` (its device build may open the card), opens the graphics card: it is tagged `gpu` and `external`, so a plain `bazel test //...` skips it
and `--config=gpu` runs it.

**Refusals.** The generator writes nothing and names the cause when:
- `device.member` does not declare the device feature;
- `[device]` is declared, a member depends on a third-party crate, and `[root] crate_lock` is not set;
- `[device]` declares a feature that no member or dependency is resolved with in the last world built (stale), or the
  testing world resolves a device feature for the device member or a crate of another module;
- `card_tests` on a name that is not a member, or `card_tests = false` on a package nothing would tag;
- a member built alone would link another member with other features than the production world gives it (an empty
  `default` excepted, which turns on nothing);
- a manifest uses what it does not model: a build script other than `build.rs`, weak (`x?/f`) or
  unmapped third-party (`crate/f`) feature entries, first-party dependencies under `[target.*]`, target triples or
  unknown cfg names (`loom` is known, and false: Bazel never sets it), a `harness` key, a `[lib] name` other than the
  package's, a dotted key in a `[lints.<tool>]` table, `[lints] workspace = true` beside lint tables, target layouts
  other than Cargo's defaults, or two targets with one Bazel name. (A target whose required features no world has is not
  refused: it is skipped, with a comment in the BUILD file.)

Paths in the metadata may use either separator; nothing written contains an absolute path.

## Android

A `cfg(...)` is evaluated over Linux and Windows, plus Android (`@platforms//os:android`, family `unix`,
`target_os = "android"`) only when the crate hub's `supported_platform_triples` lists a triple matching
`*-linux-android*`; `crate_universe` resolves only the listed triples, so an Android arm in a repo with none would name
crates the hub lacks. With an Android triple, `cfg(unix)` and `not(windows)` cover Linux and Android,
`cfg(target_os = "android")` covers Android, and a dependency on every OS of the set stays unconditional. Without one,
or with no `crate_lock` or an unreadable hub, the files are the same as before Android was modelled.

The consuming repo registers the NDK toolchain itself, in a `--config` with `--extra_toolchains=@androidndk//:all` (a
`bazel_dep(rules_android_ndk)` and an `androidndk` repo from `android_ndk_repository_extension`), never in
`MODULE.bazel`: that repo fails to fetch without `ANDROID_NDK_HOME` (build/CONTRACTS.md, phase 6).

## `[package.metadata.bazel]`

Bazel-only settings of one test or binary, which Cargo ignores:

```toml
[package.metadata.bazel.test.<name>]   # or .bin.<name> (a bin's test takes the bin table)
[package.metadata.bazel.lib]           # the library's unit test (no target name under it), see below
workspace_sources = true   # data: //:workspace_sources; CARGO_MANIFEST_DIR relative to the runfiles root
data = ["//:Cargo.lock"]   # more data labels (a root file is exported); also sets the relative CARGO_MANIFEST_DIR
cpus = 4                   # tags: cpu:4 (the test pins that many workers)
tags = ["manual"]          # more tags on the test target (a bin's test takes them too), see below
cargo = true               # the toolchain's cargo as data, its path in CARGO
size = "large"             # the test's size: small, medium, large or enormous
timeout = "long"           # the test's timeout: short, moderate, long or eternal
env = { HOST = "$(rootpath //:host)" }   # more environment (a bin's test takes only size, timeout, env and tags)
features = ["fast"]        # (test) the package's features the test is built with, on the testing base (see below)
root_alias = "gazelle"     # (bin) an alias of this binary in the root package
```

**`lib`.** The `lib` table sets the settings of the library's unit test in every test world (`unit_test`, and
`unit_<world>_test`). It takes the keys above that a test takes: `size`, `timeout`, `tags`, `env`, `data`,
`workspace_sources`, `cargo` and `cpus`, applied as an integration test applies them, except that the `CARGO_BIN_EXE_*`
variables and `CARGO_TARGET_TMPDIR` stay with integration tests. It is refused, naming the package, the section and the
key, where it has `features` or `root_alias` (the unit test is built with the package's features), where the key is
unknown, and where the package has no library or its `[lib] test = false` (the library has no unit test). The doc test,
the library itself and the variant worlds do not take it.

An unknown key, or a name that is not a target of the package, is refused, and so is a size or timeout Bazel does not take
(the error names the key and the value). `env` may not set a variable the generator sets (`CARGO`, `CARGO_BIN_EXE_<bin>`).

**`tags`.** The listed tags are added to the tags the generator derives, and the whole list is sorted without
duplicates. They go on the test target only (each world's copy of it where a test has several; a `lib` table's tags go on the
library's unit test; never on a library, a binary or a variant binary). The generator owns `external` and `gpu` (they follow the card) and `cpu:N` (`cpus` sets it):
those, an empty string, a tag with whitespace and a value that is not a string are refused, naming the package, the test,
the key and the value.

`tags = ["manual"]` keeps the test out of wildcard patterns: `bazel test //...` and `//pkg:all` skip it, and Bazel builds
it only when its label is named (`bazel test //pkg:cef_page_test`). Use it for a test that needs something the shared
gate should not fetch or build:

```toml
# crates/browser-host/Cargo.toml: the test that builds with the heavy feature
[package.metadata.bazel.test.cef_smoke]
features = ["cef"]
tags = ["manual"]

# crates/browser/Cargo.toml: the test that runs the host binary built with it
[package.metadata.bazel.test.cef_page]
tags = ["manual"]
env = { MYSPHERE_CEF_HOST = "$(rootpath //crates/browser-host:mysphere-browser-host_testing_cef)" }
data = ["//crates/browser-host:mysphere-browser-host_testing_cef"]
```

When every test of a `features` variant is `manual`, the generator tags the variant's own targets `manual` too (its
binary `<bin>_testing_<features>`, its library copies and its build-script copies): `bazel test //...` builds
untagged targets even when no test needs them, so the tests alone would not keep the variant's dependencies out of it.
Naming one of the tests builds them, as does naming the binary. When one test of the variant is not `manual`, nothing of
the variant is tagged.

A member that exists only so the crate hub holds its dependencies is tagged `manual` on every target when its library's
crate root holds no code (after comments and whitespace are stripped, only inner attributes and inner doc comments that
hold no code block, and no `doc` attribute) and it has no build script, binary, integration test, example or bench: its
library, its unit and doc tests, each world's copy and each world's alias. `bazel test //...` then does not build the crates it names. Its BUILD file is still written, and a member another
member depends on is tagged too (`manual` drops it from wildcards only).

A `data` or `env` label of the metadata that names a `<bin>_testing_<features>` binary is refused when no BUILD file
defines it: the binary exists only for a test of the same package with exactly those `features` whose source names
`CARGO_BIN_EXE_<bin>`.

### A test's own features

`features = ["a", "b"]` in a test's table builds that test with those features of its package on, in addition to the
testing world's, and resolves them as Cargo does for the package (a feature that forwards `dep/f`, turns on `dep:x`, or
reaches a member's feature does the same here). The result is a variant of the testing world:

- the test is built there only, as `<test>_test` (the testing world and the device world do not build it);
- a library gets a copy `<crate>_testing_<features>` only where its features, dependency targets or build script differ
  from the testing world's; every other crate keeps the testing world's target. The variant builds no unit tests, doc tests
  or examples;
- the test's `CARGO_BIN_EXE_<bin>` is a copy `<bin>_testing_<features>` of the binary built with the same features (the
  production binary is not reused unless its features and dependencies are equal), public like every binary, so a test of
  another package can name it in `env` or `data`;
- the name is the sorted features joined with `_` (a `-` as `_`), after the package's name when another package asks for
  the same set. Two names that come out alike (`a_b` and `a`, `b`, or a package's prefix and another's set) and a name that meets an
  existing target are refused;
- it links the testing world's label of a crate of another module (`[external.worlds] testing`).

Refused, naming the package, the test, the key and the feature: a device feature (`[device] feature` or `also`) in the list,
or one that a listed feature reaches in the device member or in a crate of another module (the card would open in a
testing-world target); a feature the package does not declare; a test that is no integration test of the package; `features`
in a bin's table; a variant that asks a crate of another module for a feature the testing world does not ask (its
`_testing` label has the features the testing world's requests chose); and a third-party crate the variant turns on that
`Cargo.lock` or the hub's lock (`[root] crate_lock`) lacks. A workspace with a test that has `features` also reads `Cargo.lock`
(to see which crates exist), so keep it in the stale test's data as with `[external.crates]`.

**Optional third-party crates.** crate_universe resolves the hub with `cargo tree` under each member's default features, so a
crate that only an optional feature turns on (`dep:x` in a feature a test asks for) is not in the hub: `@crates//:x` does
not exist, and the variant's targets fail at analysis. With `[root] crate_lock` the generator refuses it first, naming the
crate; in `MODULE.bazel.lock` mode it cannot tell.

The consumer's step (C11 in `build/CONTRACTS.md` has the same recipe for other modules' crates): add an unpublished
workspace member (`publish = false`) whose `[dependencies]` repeat each such crate's edge as the optional dependency
declares it (its own `default-features` and `features`), and list the member in the hub's `manifests`. Cargo then
resolves the crate with those features, so the lock holds it and the hub exposes it built as the variant needs it. It
works under `--locked` (the lock is an ordinary workspace lock, with one more package entry for the member) and needs no
change to the spec. The member is an ordinary workspace member: the generator gives it an ordinary `rust_library` BUILD
file, which nothing links; when the member has no code it is `manual` on every target (the rule is in the
`[package.metadata.bazel]` section above). With `[root] crate_lock` the generator also refuses a variant whose edge asks
the hub's crate for a feature the hub lacks (a hub member written with `default-features = false` and no `features`
produces that); it checks the named features, not `default`, because the lock cannot tell a crate with no `default` feature from one built
without it.

## Dependencies

None. A JSON, TOML or SHA-256 crate would bring a dozen crates into every consumer's build for one tool. The crate
carries a small JSON reader, the subset of TOML that `[lints]` and `bazel_gen.toml` use, and SHA-256 for the lock check.

## Tests (forge's `//build/bazel-gen`)

- `unit_test` (renames, build scripts and cross-package `#[path]` files: `src/rename_build_tests.rs`): the JSON and TOML readers, the configuration, the cfg evaluator, the `[lints]` reader, SHA-256, the rule
  writer, the stale comparison and the lock check, and, on small workspaces (`src/fixture_tests.rs`,
  `src/feature_world_tests.rs` for the device-production world and the per-test features), the feature worlds,
  the tags, the refusals, Windows paths, git dependency labels, package data, each `[package.metadata.bazel]` key and
  inherited lints.
- `build/tests/test-bazel-gen-bazel.sh` (in `forge-bazel`): a scratch workspace takes the module, writes its BUILD files
  with `bazel run //:gazelle`, and `bazel test //:bazel_gen_stale_test` passes, fails naming the file after a
  `Cargo.toml` edit, and passes after regenerating; with a crate hub, it passes on a repinned lock and fails naming the
  lock in each mode (a manifest edit against `MODULE.bazel.lock`; a crate the `cargo-bazel-lock.json` has and
  `Cargo.lock` lacks); and a device-production binary builds with the device feature, and a test with `features` runs
  against a binary built with them.
