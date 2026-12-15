# RustEE Benchmarks

Measured benchmark campaigns for RustEE. Every document in this folder states the exact hardware,
operating system, driver, toolchain, build profile, commit, and command lines behind its results.

Results apply only to the stated machine, software stack, and commit. Do not extrapolate them to
other CPUs, GPUs, drivers, kernels, or workloads; measure on your own target hardware.

## Campaigns

| Document | Scope | Machine | Commit | Date |
|:---------|:------|:--------|:-------|:-----|
| [Control-Plane Benchmarks](./CONTROL_PLANE_BENCHMARKS.md) | `high_contention_throughput`, `push_path`, and `idle_polls` (`euhedral-benchmarks`) | Intel Core i9-14900K (24C/32T), 61 GiB RAM, Ubuntu 26.04.1 LTS | `fd6bcd153bd8` | 2026-12-15 |
| [GPU and Memory Benchmarks](./GPU_MEMORY_BENCHMARKS.md) | `copy_rate` and `alloc_sweep` (`euhedral-memory`, CUDA and Vulkan) | Intel Core i9-14900K, NVIDIA GeForce RTX 5090 (32 GiB, PCIe Gen 5 x16), driver 615.71.09 | `fd6bcd153bd8` | 2026-12-15 |

## Running benchmarks

Run benchmarks alone on an otherwise idle machine (on this host, through `system-run --system` for
full-machine exclusion). Build release binaries before taking an exclusive hold:

```bash
# Control-plane benchmarks (default portable release profile: lto = "fat", codegen-units = 1)
mise exec -- cargo build --release -p euhedral-benchmarks --bins

# Optional host-tuned ISA build
RUSTFLAGS="-C target-cpu=native" mise exec -- cargo build --release -p euhedral-benchmarks --bins

# GPU and memory benchmarks (CUDA + Vulkan)
mise exec -- cargo build --release -p euhedral-memory --features cuda \
  --example copy_rate --example alloc_sweep
```

See [euhedral-benchmarks/README.md](../euhedral-benchmarks/README.md) for harness flags,
target-CPU builds, and PGO/BOLT notes.
