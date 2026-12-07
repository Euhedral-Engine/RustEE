# Layering & Dependencies

Every workspace crate belongs to a numbered layer from `0` to `8`. A crate may depend only on crates in strictly lower layers (`theirs < own`) -- never on a peer in the same layer and never upward, even through `[dev-dependencies]`, `[build-dependencies]`, `[target.*.dependencies]`, or optional features. [`tests/layering.rs`](../../../tests/layering.rs) (wired through [`euhedral-hashing/tests/layering.rs`](../../../euhedral-hashing/tests/layering.rs) because the workspace root is virtual) parses [`Cargo.toml`](../../../Cargo.toml) and every member's manifest (resolving `package = "..."` renames and dotted `[dependencies.*]` headers) to enforce both `every_member_has_a_layer` and `crates_depend_only_on_lower_layers`. The sole permitted self-reference is a crate naming itself in `[dev-dependencies]` to enable its own test features (`euhedral-graph`, `euhedral-memory`, `euhedral-gpu`).

## Workspace Layer DAG

```text
Layer 8:  euhedral-benchmarks
Layer 7:  euhedral-net
Layer 6:  euhedral-io                        euhedral-gpu
Layer 5:  euhedral-memory
Layer 4:  euhedral-graph
Layer 3:  euhedral-core
Layer 2:  euhedral-hardware-utils
Layer 1:  euhedral-data-structures
Layer 0:  euhedral-hashing
```

| Layer | Crate | Direct Workspace Dependencies | Optional / Dev Workspace Dependencies | Unsafe Policy |
|---:|---|---|---|---|
| 0 | [`euhedral-hashing`](../../../euhedral-hashing/Cargo.toml) | None | None | Safe Rust |
| 1 | [`euhedral-data-structures`](../../../euhedral-data-structures/Cargo.toml) | `euhedral-hashing` | None (`loom` under `cfg(loom)`) | Targeted `unsafe` (queues, atomics, `ClaimCell`, `Slab`) |
| 2 | [`euhedral-hardware-utils`](../../../euhedral-hardware-utils/Cargo.toml) | `euhedral-data-structures` | None | Platform FFI (`libc`, `windows-sys`) + lock-free pointer mailboxes |
| 3 | [`euhedral-core`](../../../euhedral-core/Cargo.toml) | `euhedral-hashing`, `euhedral-data-structures`, `euhedral-hardware-utils` | None | Targeted `unsafe` (`FrameBox` vtable, `SourceCell`, `DownstreamSlot`, `KeySlot`, `views`) |
| 4 | [`euhedral-graph`](../../../euhedral-graph/Cargo.toml) | `euhedral-data-structures`, `euhedral-hardware-utils`, `euhedral-core` | Self (`features = ["testing"]`) | `#![deny(unsafe_code)]`; explicit `#[allow]` only in `Sequencer`, `stage_graph`, `host_completion` and `retire_slot` |
| 5 | [`euhedral-memory`](../../../euhedral-memory/Cargo.toml) | `euhedral-hashing`, `euhedral-data-structures`, `euhedral-hardware-utils`, `euhedral-core`, `euhedral-graph` | Self (`features = ["fake"]`) | `unsafe_op_in_unsafe_fn = "deny"`, `undocumented_unsafe_blocks = "warn"`; runtime `dlopen`/`LoadLibrary` for CUDA |
| 6 | [`euhedral-io`](../../../euhedral-io/Cargo.toml) | `euhedral-data-structures`, `euhedral-core`, `euhedral-graph`, `euhedral-memory` | Dev: `euhedral-graph` (`testing`), `euhedral-memory` (`fake`) | `unsafe_op_in_unsafe_fn = "deny"`, `undocumented_unsafe_blocks = "warn"`; owns all OS ring/socket/kTLS `unsafe` |
| 6 | [`euhedral-gpu`](../../../euhedral-gpu/Cargo.toml) | `euhedral-hashing`, `euhedral-data-structures`, `euhedral-core`, `euhedral-graph`, `euhedral-memory` | Optional/dev `euhedral-hardware-utils` (`feature = "fake"`); self (`features = ["fake", "test-hooks"]`); dev `euhedral-graph` (`testing`) | `unsafe_op_in_unsafe_fn = "deny"`, `undocumented_unsafe_blocks = "warn"` |
| 7 | [`euhedral-net`](../../../euhedral-net/Cargo.toml) | `euhedral-hashing`, `euhedral-data-structures`, `euhedral-core`, `euhedral-graph`, `euhedral-io` | Dev: `euhedral-graph` (`testing`), `euhedral-hardware-utils` | `#![forbid(unsafe_code)]` (`unsafe_code = "deny"` in manifest, `#![forbid(unsafe_code)]` in `src/lib.rs`) |
| 8 | [`euhedral-benchmarks`](../../../euhedral-benchmarks/Cargo.toml) | `euhedral-data-structures`, `euhedral-hardware-utils`, `euhedral-core` | None (`publish = false`) | Safe harness + targeted `unsafe` in lock-free tallies |

## Structural Consequences of Same-Layer Isolation

When two crates sit at the same layer, shared abstractions live in a lower layer rather than introducing a sideways dependency:

- **Layer 6 (`euhedral-io` vs. `euhedral-gpu`):** Neither crate depends on the other. Both build on `euhedral-memory` (Layer 5) for caller-owned host memory (`IoMemory`, `HostSlotLease`, `HostAllocation`) and on `euhedral-graph` (Layer 4) for scheduling and timelines.
- **Zero-copy host memory across `euhedral-memory`, `euhedral-io`, and `euhedral-net`:** `euhedral-memory` (Layer 5) defines `unsafe trait IoMemory` and implements it unconditionally for `Vec<u8>`, `HostSlotLease`, and `HostAllocation` ([`euhedral-memory/src/io.rs`](../../../euhedral-memory/src/io.rs)). `euhedral-io` (Layer 6) re-exports `IoMemory`, accepts `B: IoMemory` directly in `read_into` / `write_from`, and wraps `M: IoMemory` safely into `OwnedSlice::from_io_memory` ([`euhedral-io/src/vectored.rs`](../../../euhedral-io/src/vectored.rs)). `euhedral-net` (Layer 7, `#![forbid(unsafe_code)]`) wraps that `OwnedSlice` in `Piece::from_owned_memory` ([`euhedral-net/src/piece.rs`](../../../euhedral-net/src/piece.rs)) with zero copies and zero `unsafe` in `euhedral-net`.
- **Shared CUDA Driver (`euhedral-memory` -> `euhedral-gpu`):** Because `euhedral-memory` (Layer 5) sits below `euhedral-gpu` (Layer 6), `euhedral-memory::cuda` owns the process-wide runtime-loaded `Driver` (`libcuda.so.1` / `nvcuda.dll`) and primary-context `Device` (`cuDevicePrimaryCtxRetain`). `euhedral-gpu` reuses that exact `Driver` handle (`Driver::symbol` for stream/graph/module/occupancy/tensor-map entry points) and `Arc<Device>`, guaranteeing one `dlopen` and one primary context per GPU in the process.

## Cargo Feature Design Rules

`@euhedral_build//bazel-gen` compiles the workspace in three consistent feature worlds (`production`, `testing`, `cuda_testing`; see [Cargo, Bazel & CI](../build-and-testing/cargo-and-bazel.md)). Every Cargo feature addition must satisfy four invariants:

1. **Production world consistency:** Any workspace member built alone with its default features must resolve every workspace dependency with the exact same features as the workspace `production` world (empty `default = []` excepted). Taking a lower workspace crate with `default-features = false` is allowed when that lower crate's `default` is already empty (`euhedral-graph`, `euhedral-memory`), and avoids accidentally pulling test features if defaults ever change.
2. **Test doubles stay out of `production`:** Deterministic test backends (`euhedral-graph/testing`, `euhedral-memory/fake`, `euhedral-gpu/fake`, `euhedral-gpu/test-hooks`) are off by default and enabled for tests via self `[dev-dependencies]`. Production libraries must compile cleanly with zero dead-code warnings under `cargo clippy --workspace --lib -- -D warnings`.
3. **Device feature isolation:** `euhedral-memory/cuda` is the designated device feature in [`bazel_gen.toml`](../../../bazel_gen.toml). No crate's `[dependencies]` or `[dev-dependencies]` may enable `cuda` unconditionally; otherwise the `testing` world would resolve `euhedral-memory/cuda`, causing `bazel-gen` to refuse generation so untagged `bazel test //...` runs never touch a physical GPU.
4. **No `build.rs` or CUDA link-time dependencies:** No crate in the workspace uses a `build.rs` script or links against CUDA toolkit libraries at build time. CUDA driver (`libcuda`) and compiler (`libnvrtc`) libraries are loaded dynamically at run time so Linux and Windows builds remain hermetic.

## Third-Party Dependency Policy

External dependencies are restricted to runtime-free, sans-IO, or OS-binding crates that build cleanly on `x86_64-unknown-linux-gnu`, `aarch64`, and `x86_64-pc-windows-msvc` under both Cargo and `rules_rust` `crate_universe`:

- **Forbidden:** External async runtimes and reactor-coupled protocol stacks (`tokio`, `mio`, `hyper`, `h2`, `h3`, `quinn`), external lock crates (`parking_lot`, `spin`, `lock_api` -- all banned in [`clippy.toml`](../../../clippy.toml)), and heavy utility trees where a small first-party module suffices.
- **Permitted:** Minimal OS bindings (`libc`, `io-uring`, `windows-sys`), `log`, refcounted buffers (`bytes`), sans-IO TLS and QUIC state machines (`rustls`, `rustls-pki-types`, `rustls-webpki`, `aws-lc-rs`, `quinn-proto` in `euhedral-net`), `loom` behind `[target.'cfg(loom)'.dependencies]`, and `ash` in `euhedral-memory` `[dev-dependencies]` for the standalone `alloc_sweep` comparison example.
