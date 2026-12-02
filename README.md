# RustEE

RustEE is an asynchronous scheduler and runtime for Rust, a hybrid of an event-driven architecture
and a CUDA-like system. A **Frame** is the kernel: a unit of work. A graph is Frames chained through
their lifecycle events, each finished frame handing the next one on. A **LatticeSource** is a
programmable stream that the lattice's workers pull frames from or request them from. The lattice
runs one pinned worker per core, routes frames by their routing hash and routing policy, keeps
ordered frames in order on their owning CPU, and lets idle workers steal the rest. RustEE is a port
of a Java runtime of the same design. It runs on x86 and
arm64 (Linux, macOS and Windows back ends) and is untested on mobile.

## Crates

| Crate | What it is |
|---|---|
| [`euhedral-core`](euhedral-core/README.md) | Frames, the lattice (shards, fragments, caches), ingest sinks, routing and execution. |
| [`euhedral-hardware-utils`](euhedral-hardware-utils/README.md) | CPU topology, thread affinity, pinned executors and resource-pressure monitoring. |
| [`euhedral-data-structures`](euhedral-data-structures/README.md) | Cache-line padded atomics, lock-free chunked queues, claim/lifecycle sync cells, and plain hot-path collections (`IndexedHeap`, `Slab`, intrusive `ListHead`/`ListLink`, `IndexPool`, `U32SlotMap`). |
| [`euhedral-hashing`](euhedral-hashing/README.md) | xxHash64 and 32-bit `XXH32` avalanche mixing for routing keys, ordered-chain ids, slot maps, and vectors. |
| [`euhedral-memory`](euhedral-memory/README.md) | A location-agnostic memory and residency planner: budgets, owners with lifetimes, claims with priorities, give-back as frames, admission, arenas and a leak check; CUDA allocation backends (feature `cuda`). |
| [`euhedral-graph`](euhedral-graph/README.md) | No-wait dataflow on the lattice: completions, a sequencer, joins, device lanes and stage graphs. |
| [`euhedral-io`](euhedral-io/README.md) | Asynchronous file, directory, and socket I/O whose completions are frames: `AsyncIo` (io_uring and positional fallback on Linux/Android; IoRing and completion ports on Windows), reusable `IoFrame` completions, `VectoredBuf`, UDP `PKTINFO`/ECN/GSO/GRO, and Linux `SOL_TLS` kTLS. |
| [`euhedral-net`](euhedral-net/README.md) | Unified HTTP/1.1, HTTP/2, and HTTP/3 transport on the lattice: zero-copy `Piece`/`PieceChain`, sans-IO codecs, TLS 1.2/1.3 + kTLS, `AsyncDnsResolver`, `EuhedralHttpServer`, and `EuhedralHttpClient` across all four streaming shapes. |
| [`euhedral-gpu`](euhedral-gpu/README.md) | Asynchronous, backend-neutral GPU access: streams as device lanes, markers, retirement as frames, kernels loaded at run time, graph record and replay (CUDA backend, feature `cuda`). |
| [`euhedral-benchmarks`](euhedral-benchmarks/README.md) | End-to-end benchmarks of the control plane: the high-contention throughput benchmark. |

The crates form layers, and a crate builds only on lower ones. No cycles: nothing below `euhedral-gpu` depends on it,
not even through a dev-dependency or a feature (`euhedral-gpu/tests/layering.rs` checks every manifest).

0. `euhedral-hashing` (zero workspace dependencies).
1. `euhedral-data-structures`, on `euhedral-hashing`.
2. `euhedral-hardware-utils`, on `euhedral-data-structures` (its lifecycle locks).
3. `euhedral-core`, on the lower utility layers.
4. `euhedral-graph` and `euhedral-io`, on `euhedral-core` (and the utilities they use).
5. `euhedral-memory`, on `euhedral-core`, `euhedral-graph` and the utilities; and `euhedral-net`, which sits on `euhedral-io` and `euhedral-graph`.
6. `euhedral-gpu`, on `euhedral-core`, `euhedral-graph`, `euhedral-memory` and `euhedral-hashing`.
7. `euhedral-benchmarks`, on `euhedral-core` and the utilities.

The numbers are the layers of `layering.rs`, and the [glossary](GLOSSARY.md) orders its terms by them.

- [`GLOSSARY.md`](GLOSSARY.md): the layers, what RustEE handles for you, the lifecycles and invariants, and every term a user of RustEE meets, with links to the code. Each crate's own `GLOSSARY.md` holds its implementation-level terms.
- [`CHANGELOG.md`](CHANGELOG.md): changes to the lattice's execution model, newest first.

## Documentation

The [`wiki/`](wiki/INDEX.md) organizes RustEE's architecture, contracts, and tuning guides into three pillars:

- [`wiki/using/`](wiki/using/INDEX.md): building applications on RustEE — runtime guarantees, frame and source wiring, dataflow, async I/O, HTTP/1.1–HTTP/3, memory planning, GPU streams, and teardown contracts.
- [`wiki/optimizing/`](wiki/optimizing/INDEX.md): workload tuning by trade-off — cache/SMT/NUMA locality, batching vs. head-of-line blocking, zero-allocation steady state, kernel/NIC offloads, GPU/DMA pipelining, worker idling, observability, and PGO/BOLT builds.
- [`wiki/internals/`](wiki/internals/INDEX.md): contributor reference — crate layering, lock-free hot-path enforcement, internal memory orderings, per-crate architecture, deterministic test harnesses, and Cargo/Bazel rules.

For symbol-level API reference, build and open workspace `rustdoc`:

```sh
mise exec -- cargo doc --no-deps --workspace --open
```

## Build and test

The toolchain is pinned in [`mise.toml`](mise.toml) (Rust 1.99.1 with rustfmt and Clippy). With
[mise](https://mise.jdx.dev) installed:

```sh
mise install
mise exec -- cargo build --workspace
mise exec -- cargo test --workspace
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
path of 260 characters, and the budget is in the [Bazel design](docs/design/bazel.md).

## Pull requests

A pull request's workflow (`.gitea/workflows/ci.yml`, the twin of `.github/workflows/ci.yml`; a test pins the two
together) runs the checks, Miri for the affected crates and the Linux tests, and has GitHub Actions run the Windows job
and report the result. It ends in the one check to require, `ci / ci-ok (pull_request)`, which must succeed before the
merge, and the history is semi-linear: the branch must contain the target. Bring a branch up to date with a merge, never
a rebase or a force-push:

```sh
git fetch gitea && git merge gitea/main && git push gitea <branch>
```
