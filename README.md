# RustEE

RustEE is an asynchronous scheduler and runtime for Rust, a hybrid of an event-driven architecture
and a CUDA-like system. A **Frame** is the kernel: a unit of work. A graph is Frames chained through
their lifecycle events, each finished frame handing the next one on. A **LatticeSource** is a
programmable stream that the lattice's workers pull frames from or request them from. The lattice
runs one worker per core, keeps ordered frames in order, and spreads the rest across idle workers. RustEE is a port
of a Java runtime of the same design. It runs on x86 and
arm64 (Linux, macOS and Windows back ends) and is untested on mobile.

## Crates

| Crate | What it is |
|---|---|
| [`euhedral-core`](euhedral-core/README.md) | Frames, the lattice, ingest sinks, routing and execution. |
| [`euhedral-hardware-utils`](euhedral-hardware-utils/README.md) | CPU topology, thread affinity, pinned executors and resource-pressure monitoring. |
| [`euhedral-data-structures`](euhedral-data-structures/README.md) | Padded atomics, queues, sync cells, and plain collections (`IndexedHeap`, `Slab`, `ListHead`/`ListLink`, `IndexPool`, `U32SlotMap`). |
| [`euhedral-hashing`](euhedral-hashing/README.md) | xxHash64 and 32-bit `XXH32` mixing for routing keys, ordered-chain ids, slot maps, and vectors. |
| [`euhedral-memory`](euhedral-memory/README.md) | A memory and residency planner: budgets, owners, claims with priorities, admission, arenas and a leak check; CUDA allocation backends (feature `cuda`). |
| [`euhedral-graph`](euhedral-graph/README.md) | No-wait dataflow on the lattice: completions, a sequencer, joins, device lanes and stage graphs. |
| [`euhedral-io`](euhedral-io/README.md) | Asynchronous file, directory, and socket I/O whose completions are frames: `AsyncIo`, `IoFrame`, `VectoredBuf`, UDP offloads, and Linux kTLS. |
| [`euhedral-net`](euhedral-net/README.md) | Unified HTTP/1.1, HTTP/2, and HTTP/3 transport on the lattice: `Piece`/`PieceChain`, sans-IO codecs, TLS 1.2/1.3 + kTLS, `AsyncDnsResolver`, `EuhedralHttpServer`, and `EuhedralHttpClient` across all four streaming shapes. |
| [`euhedral-gpu`](euhedral-gpu/README.md) | Asynchronous, backend-neutral GPU access: streams as device lanes, markers, retirement as frames, kernels loaded at run time, graph record and replay (CUDA backend, feature `cuda`). |
| [`euhedral-media`](euhedral-media/README.md) | Backend-neutral video and audio media primitives on the control plane: bitstream framing, completion pacing, surface pools, codec sessions, lock runners, and optional NVIDIA NVDEC/NVENC backends (features `nvdec`, `nvenc`, `nvidia`, `cuda`). |
| [`euhedral-benchmarks`](euhedral-benchmarks/README.md) | End-to-end benchmarks of the control plane: the high-contention throughput benchmark. |

The crates form layers, and a crate builds only on lower ones. No cycles: nothing may depend on a crate in its own or a higher layer,
not even through a dev-dependency or a feature (`tests/layering.rs` checks every manifest).

0. `euhedral-hashing` (zero workspace dependencies).
1. `euhedral-data-structures`, on `euhedral-hashing`.
2. `euhedral-hardware-utils`, on `euhedral-data-structures` (its lifecycle locks).
3. `euhedral-core`, on the lower utility layers.
4. `euhedral-graph`, on `euhedral-core` (and the utilities it uses).
5. `euhedral-memory`, on `euhedral-core`, `euhedral-graph` and the utilities it uses.
6. `euhedral-io`, on `euhedral-core`, `euhedral-graph`, `euhedral-memory` and the utilities it uses; and `euhedral-gpu`, on `euhedral-core`, `euhedral-graph`, `euhedral-memory` and the utilities it uses.
7. `euhedral-net`, on `euhedral-io`, `euhedral-graph`, `euhedral-core` and the utilities it uses; and `euhedral-media`, on `euhedral-gpu`, `euhedral-memory`, `euhedral-graph`, `euhedral-core` and the utilities it uses.
8. `euhedral-benchmarks`, on `euhedral-core` and the utilities.

The numbers are the layers `tests/layering.rs` enforces. Execution-model and API history is tracked in [`CHANGELOG.md`](CHANGELOG.md), newest first.

## Documentation

The [`wiki/`](wiki/INDEX.md) organizes RustEE's architecture, contracts, and tuning guides into three pillars:

- [`wiki/using/`](wiki/using/INDEX.md): building applications on RustEE (runtime guarantees, frames and sources, dataflow, async I/O, HTTP, memory planning, GPU streams, and teardown).
- [`wiki/optimizing/`](wiki/optimizing/INDEX.md): workload tuning by trade-off (locality, batching, offloads, GPU pipelining, worker idling, observability, and PGO/BOLT builds).
- [`wiki/internals/`](wiki/internals/INDEX.md): contributor reference (layering, per-crate architecture, test harnesses, and build rules).
- Per-crate architecture docs: [`docs/euhedral-core/`](docs/euhedral-core/), [`docs/euhedral-graph/`](docs/euhedral-graph/), [`docs/euhedral-memory/`](docs/euhedral-memory/README.md), [`docs/euhedral-net/`](docs/euhedral-net/README.md), [`docs/euhedral-gpu/`](docs/euhedral-gpu/README.md), and [`docs/euhedral-media/`](docs/euhedral-media/README.md).
- [`benchmarks/`](benchmarks/README.md): recorded benchmark campaigns with full hardware, OS, driver, toolchain, and reproduction details.

For symbol-level API reference, build and open workspace `rustdoc`:

```sh
mise exec -- cargo doc --no-deps --workspace --open
```

## Build and test

The toolchain is pinned in [`mise.toml`](mise.toml) (Rust 1.100.1 with rustfmt and Clippy). With
[mise](https://mise.jdx.dev) installed:

```sh
mise install
mise exec -- cargo build --workspace
mise exec -- cargo test --workspace
mise exec -- bash scripts/ci/workspace_checks.sh  # layering, toolchain, locks and Verus trust
mise exec -- cargo test -p euhedral-core   # one crate
```

Linux builds also need a C linker and libc headers (`sudo apt install build-essential` on
Ubuntu/Debian). Some `euhedral-core` tests need an SMT core or two whole cores the process may run
on, and pass without checking anything when the host lacks them; see the
[`euhedral-core` README](euhedral-core/README.md#build-and-test). Each crate README's examples run as
doctests.

Bazel builds and tests the same crates on Linux (`bazel build //...`, `bazel test //...`; device tests are tagged
`gpu` and run with `bazel test --config=gpu //...` inside a card grant, e.g.
`system-run --gpu shared:8 --mem 16G -- bazel test --config=gpu //...`; a test that finds no driver, card or NVRTC
then fails instead of skipping). The `BUILD.bazel` files are generated from the Cargo manifests: after changing a
crate's manifest or adding, removing or renaming a target, regenerate them with `bazel run //:gazelle` and commit them. The generator is the shared one in the `euhedral_build`
module ([`build/module/bazel-gen`](build/module/bazel-gen/README.md)), configured by [`bazel_gen.toml`](bazel_gen.toml).
On Windows, set a short output base (`startup --output_base=C:/b` in `user.bazelrc`, the personal layer, until forge's machine layer can set it): the linker opens no
path of 260 characters, and the budget is in the [Bazel design](docs/bazel/architecture.md).

## Pull requests

A pull request's workflow (`.gitea/workflows/ci.yml`, the twin of `.github/workflows/ci.yml`; a test pins the two
together) runs Bazel Clippy, tests, release stress tests, and GPU device tests across Linux and Windows, plus Cargo
checks that Bazel does not cover (rustfmt, rustdoc, Android target check, loom models, and Miri shards). It ends in
the one check to require, `ci / ci-ok (pull_request)`, which must succeed before the merge, and the history is
semi-linear: the branch must contain the target. Bring a branch up to date with a merge, never a rebase or a
force-push:

```sh
git fetch gitea && git merge gitea/main && git push gitea <branch>
```
